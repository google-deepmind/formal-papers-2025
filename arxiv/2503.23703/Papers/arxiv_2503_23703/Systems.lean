module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Cristhian Garay López,
   "Minimal solutions of tropical linear differential systems", arXiv:2503.23703v1,
   https://arxiv.org/abs/2503.23703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23703.LinearPolys
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith

/-!
# Systems of Tropical Linear Differential Equations

This module formalizes Section 4 (introduction) of Grigoriev and Garay López, *Minimal solutions
of tropical linear differential systems* (`arXiv:2503.23703v1`), together with existence of regular
strongly-generic systems satisfying the Section 5 lower-bound coefficient inequalities:

- Underdetermined non-holonomicity (Proposition 4.1 (i)): any system of $m$ TLDEs
  in $n$ unknowns with $m < n$ is non-holonomic (`not_isHolonomic_of_lt`).
- Tropical determinant and weak vanishing characterization of system genericity
  (`tropDet`, `TropDetWeaklyVanishes`, `sysIsGeneric_iff_tropDet`).
- Existence of regular strongly-generic square systems and lower-bound witness systems
  (`cycNext`, `SysSatisfiesLowerIneqs`, `exists_sys_regular_stronglyGeneric_lower`,
  `exists_sys_regular_stronglyGeneric`).
- High-variable tropical linear system reduction for a fixed low part $L$, finite-branching
  bounds for non-homogeneous equations, and the homogeneous shift non-holonomicity criterion
  (`highLinCoeff`, `highLinConst`, `highCombine`, `highLinTerm`,
  `isSol_highCombine_iff_tropVanishes`, `highLin_pair_bounds`, `highLin_singleton_eq`,
  `highLin_branching_cases`, `isSysSol_high_shift`, `not_isHolonomic_of_high_sysSol`).
-/

public section

namespace Papers.arxiv_2503_23703

/-! ### Non-holonomicity of underdetermined systems -/

section Underdetermined

/-- If a system admits finite nonzero solutions whose entries are all arbitrarily large, then the
system has infinitely many minimal nonzero solutions and is therefore non-holonomic. -/
theorem not_isHolonomic_of_arbitrarily_large_finite_sol {m n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem m k}
    (h : ∀ B : ℕ, ∃ S : Fin n → Set ℕ,
      IsSysSol sys S ∧ S ≠ ⊥ ∧ (∀ j, (S j).Finite) ∧ ∀ j, ∀ x ∈ S j, B ≤ x) :
    ¬ IsHolonomic sys := by
  classical
  intro hfin
  let F : Finset (Fin n → Set ℕ) := hfin.toFinset
  have hrep : ∀ T : Fin n → Set ℕ, ∃ x : ℕ, T ∈ F → ∃ j : Fin n, x ∈ T j := fun T ↦ by
    by_cases hTF : T ∈ F
    · have hne : T ≠ ⊥ := (mem_minNonzero_iff.mp ((Set.Finite.mem_toFinset hfin).mp hTF)).1.2
      have hex : ∃ j : Fin n, (T j).Nonempty := by
        by_contra hall; push Not at hall; exact hne (funext fun j ↦ hall j)
      obtain ⟨j, x, hx⟩ := hex
      exact ⟨x, fun _ ↦ ⟨j, hx⟩⟩
    · exact ⟨0, fun h' ↦ (hTF h').elim⟩
  choose rep hrep_spec using hrep
  obtain ⟨S, hSsol, hSne, hSfin, hSge⟩ := h ((F.image rep).sup id + 1)
  obtain ⟨T, hTS, hTmin⟩ := exists_minimal_le_of_finite
    (P := fun X ↦ X ∈ sysSolSet sys ∧ X ≠ ⊥) ⟨hSsol, hSne⟩ hSfin
  have hTF : T ∈ F := (Set.Finite.mem_toFinset hfin).mpr hTmin
  obtain ⟨j, hj⟩ := hrep_spec T hTF
  have hgeB := hSge j (rep T) (hTS j hj)
  have hleSup : rep T ≤ (F.image rep).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem rep hTF)
  omega

/-- Over $\mathbb{Q}[X]$, any $m \times n$ monomial matrix $(X^{e_{l, j}})$ with $m < n$ has a
nonzero polynomial vector in its right kernel. -/
private lemma exists_poly_kernel_of_lt {m n : ℕ} (hmn : m < n) (e : Fin m → Fin n → ℕ) :
    ∃ w : Fin n → Polynomial ℚ, w ≠ 0 ∧
      ∀ l : Fin m, ∑ j : Fin n, Polynomial.X ^ (e l j) * w j = 0 := by
  classical
  let K := FractionRing (Polynomial ℚ)
  let M : Matrix (Fin m) (Fin n) K :=
    fun l j ↦ algebraMap (Polynomial ℚ) K (Polynomial.X ^ (e l j))
  have hker_pos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hdom : Module.finrank K (Fin n → K) = n := by simp
    have hcod : Module.finrank K (Fin m → K) = m := by simp
    have hrange : Module.finrank K (LinearMap.range M.mulVecLin) ≤ m := by
      simpa [hcod] using Submodule.finrank_le (LinearMap.range M.mulVecLin)
    omega
  have _ : Nontrivial (LinearMap.ker M.mulVecLin) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker M.mulVecLin)
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hMv : ∀ l : Fin m, ∑ j : Fin n, M l j * v j = 0 := fun l ↦ by
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
      congr_fun (LinearMap.mem_ker.mp hv_ker) l
  have hfrac : ∀ j : Fin n, ∃ num den : Polynomial ℚ, den ≠ 0 ∧
      algebraMap (Polynomial ℚ) K den * v j = algebraMap (Polynomial ℚ) K num := fun j ↦ by
    obtain ⟨num, den, hden_mem, hdiv⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) (v j)
    have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden_mem
    have hden_K : algebraMap (Polynomial ℚ) K den ≠ 0 := fun h0 ↦
      hden_ne (IsFractionRing.injective (Polynomial ℚ) K (by simpa using h0))
    exact ⟨num, den, hden_ne, by rw [← hdiv, mul_div_cancel₀ _ hden_K]⟩
  choose num den hden_ne hden_eq using hfrac
  let D : Polynomial ℚ := ∏ j : Fin n, den j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden_ne j
  let w : Fin n → Polynomial ℚ := fun j ↦ (∏ j' ∈ Finset.univ.erase j, den j') * num j
  have hw_map : ∀ j : Fin n,
      algebraMap (Polynomial ℚ) K (w j) = algebraMap (Polynomial ℚ) K D * v j := fun j ↦ by
    have hD_eq : D = (∏ j' ∈ Finset.univ.erase j, den j') * den j := by
      rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ j)).symm
    calc algebraMap (Polynomial ℚ) K (w j)
        = algebraMap (Polynomial ℚ) K (∏ j' ∈ Finset.univ.erase j, den j') *
            (algebraMap (Polynomial ℚ) K (den j) * v j) := by simp [w, map_mul, hden_eq j]
      _ = algebraMap (Polynomial ℚ) K D * v j := by rw [← mul_assoc, ← map_mul, ← hD_eq]
  refine ⟨w, fun hw0 ↦ hv0 (funext fun j ↦ ?_), fun l ↦ ?_⟩
  · have hD_K : algebraMap (Polynomial ℚ) K D ≠ 0 := fun h0 ↦
      hD_ne (IsFractionRing.injective (Polynomial ℚ) K (by simpa using h0))
    exact (mul_eq_zero.mp (by rw [← hw_map j, hw0, Pi.zero_apply, map_zero])).resolve_left hD_K
  · apply IsFractionRing.injective (Polynomial ℚ) K
    calc algebraMap (Polynomial ℚ) K (∑ j : Fin n, Polynomial.X ^ (e l j) * w j)
        = ∑ j : Fin n, M l j * (algebraMap (Polynomial ℚ) K D * v j) := by
          simp only [map_sum, map_mul, hw_map, M]
      _ = algebraMap (Polynomial ℚ) K D * ∑ j : Fin n, M l j * v j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = algebraMap (Polynomial ℚ) K 0 := by rw [hMv l, mul_zero, map_zero]

/-- Any underdetermined system of $m$ TLDEs in $n$ unknowns with $m < n$ is non-holonomic. -/
theorem not_isHolonomic_of_lt {m n : ℕ} (hmn : m < n) {k : Fin n → ℕ} (sys : TLDESystem m k) :
    ¬ IsHolonomic sys := by
  classical
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.zero_lt_of_lt hmn⟩, Finset.mem_univ _⟩
  let f : Fin m → Fin n → ℤ := fun l j ↦ evalA (sys l) j (k j) - (k j : ℤ)
  let c : Fin m → ℤ := fun l ↦ (Finset.univ.image (f l)).min' (huniv_ne.image _)
  have hc_le : ∀ l j, c l ≤ f l j := fun l j ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem (f l) (Finset.mem_univ j))
  let e : Fin m → Fin n → ℕ := fun l j ↦ (f l j - c l).toNat
  have he_eq : ∀ l j, (e l j : ℤ) = f l j - c l := fun l j ↦
    Int.toNat_of_nonneg (sub_nonneg.mpr (hc_le l j))
  obtain ⟨w, hw_ne, hker⟩ := exists_poly_kernel_of_lt hmn e
  let J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ w j ≠ 0)
  have hJ_ne : J.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hw_ne; funext j; by_contra hj
    exact Finset.notMem_empty j (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  apply not_isHolonomic_of_arbitrarily_large_finite_sol
  intro B₀
  let B : ℕ := max B₀ (Finset.univ.sup k)
  have hkB : ∀ j : Fin n, k j ≤ B := fun j ↦
    le_trans (Finset.le_sup (f := k) (Finset.mem_univ j)) (le_max_right _ _)
  let S : Fin n → Set ℕ := fun j ↦ if w j = 0 then ∅ else {(w j).natTrailingDegree + B}
  have hS_of_J : ∀ j ∈ J, S j = {(w j).natTrailingDegree + B} := fun j hj ↦ by
    have hwj : w j ≠ 0 := (Finset.mem_filter.mp hj).2
    simp [S, hwj]
  refine ⟨S, ?_, ?_, fun j ↦ by by_cases hwj : w j = 0 <;> simp [S, hwj], fun j x hx ↦ ?_⟩
  · intro l
    let deg : Fin n → ℕ := fun j ↦ e l j + (w j).natTrailingDegree
    let dmin : ℕ := (J.image deg).min' (hJ_ne.image deg)
    obtain ⟨j₁, hj₁J, hj₁_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (J.image deg) _)
    have hj₁_w : w j₁ ≠ 0 := (Finset.mem_filter.mp hj₁J).2
    have hdeg_ge : ∀ j ∈ J, dmin ≤ deg j := fun j hj ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem deg hj)
    have hex_j₂ : ∃ j₂ ∈ J, j₂ ≠ j₁ ∧ deg j₂ = dmin := by
      by_contra hall; push Not at hall
      have hcoeff0 : ∑ j : Fin n, (Polynomial.X ^ (e l j) * w j).coeff dmin = 0 := by
        simpa [map_sum, Polynomial.lcoeff_apply] using congr_arg (Polynomial.lcoeff ℚ dmin) (hker l)
      have hother : ∀ j ∈ Finset.univ, j ≠ j₁ →
          (Polynomial.X ^ (e l j) * w j).coeff dmin = 0 := fun j _ hne ↦ by
        by_cases hwj : w j = 0
        · simp [hwj]
        · have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwj⟩
          have hlt : dmin < e l j + (w j).natTrailingDegree :=
            lt_of_le_of_ne (hdeg_ge j hjJ) (Ne.symm (hall j hjJ hne))
          rw [Polynomial.coeff_X_pow_mul']
          split_ifs with hle
          · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
          · rfl
      have hdmin_eq : e l j₁ + (w j₁).natTrailingDegree = dmin := hj₁_eq
      rw [Finset.sum_eq_single j₁ hother (fun h ↦ (h (Finset.mem_univ j₁)).elim),
        Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
        show dmin - e l j₁ = (w j₁).natTrailingDegree by omega] at hcoeff0
      exact (Polynomial.mem_support_iff.mp (Polynomial.natTrailingDegree_mem_support_of_ne_zero
        hj₁_w)) hcoeff0
    obtain ⟨j₂, hj₂J, hj₂_ne, hj₂_eq⟩ := hex_j₂
    have hval_J : ∀ j ∈ J, tropEval1 (sys l j) (S j) =
        ((c l + (deg j : ℤ) + (B : ℤ) : ℤ) : WithTop ℤ) := fun j hj ↦ by
      have hge_k : k j ≤ (w j).natTrailingDegree + B := le_trans (hkB j) (Nat.le_add_left _ _)
      rw [hS_of_J j hj, ← coe_evalA1_eq_tropEval1_singleton]
      congr 1
      rw [evalA1_eq_add_sub_of_ge (sys l j) hge_k]
      have hej := he_eq l j
      simp only [evalA_eq_evalA1, f, deg] at hej ⊢; omega
    have heval_eq : tropEval (sys l) S = ((c l + (dmin : ℤ) + (B : ℤ) : ℤ) : WithTop ℤ) := by
      rw [tropEval_eq_inf_tropEval1]
      apply le_antisymm
      · exact le_trans (Finset.inf_le (Finset.mem_univ j₁)) (by rw [hval_J j₁ hj₁J, hj₁_eq])
      · refine Finset.le_inf fun j _ ↦ ?_
        by_cases hwj : w j = 0
        · simp [S, hwj]
        · have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwj⟩
          rw [hval_J j hjJ, WithTop.coe_le_coe]; have := hdeg_ge j hjJ; omega
    have hattain : ∀ j ∈ J, deg j = dmin →
        ∃ i : Fin (k j + 1), tldeTerm (sys l) S ⟨j, i⟩ = tropEval (sys l) S := fun j hj hdj ↦ by
      let q := (w j).natTrailingDegree + B
      obtain ⟨i, hiq, hAi⟩ := exists_evalA1_eq (sys l j) q
      refine ⟨i, ?_⟩
      rw [heval_eq, tldeTerm_def]
      dsimp only
      rw [hS_of_J j hj, tropVal_singleton_of_le hiq, ← WithTop.coe_add]
      congr 1
      have h1 : ((evalA1 (sys l j) q : ℤ) : WithTop ℤ) =
          ((c l + (dmin : ℤ) + (B : ℤ) : ℤ) : WithTop ℤ) := by
        rw [coe_evalA1_eq_tropEval1_singleton, ← hS_of_J j hj, hval_J j hj, hdj]
      have h2 := WithTop.coe_eq_coe.mp h1
      omega
    obtain ⟨i₁, hi₁⟩ := hattain j₁ hj₁J hj₁_eq
    obtain ⟨i₂, hi₂⟩ := hattain j₂ hj₂J hj₂_eq
    exact isSol_iff.mpr (Or.inr ⟨⟨j₁, i₁⟩, ⟨j₂, i₂⟩,
      fun h ↦ hj₂_ne (by cases h; rfl), hi₁, hi₂⟩)
  · obtain ⟨j₀, hj₀⟩ := hJ_ne
    intro hbot
    have := congr_fun hbot j₀
    rw [hS_of_J j₀ hj₀] at this
    exact Set.singleton_ne_empty _ this
  · by_cases hwj : w j = 0
    · simp [S, hwj] at hx
    · simp only [S, hwj, ite_false, Set.mem_singleton_iff] at hx
      have hB₀ : B₀ ≤ B := le_max_left _ _
      omega

end Underdetermined

/-! ### Tropical determinant and genericity -/

section TropicalDeterminant

/-- The tropical determinant $\mathrm{tdet}(M) = \min_{\sigma \in S_n} \sum_l M_{l, \sigma(l)}$
of an $n \times n$ integer matrix `M`. -/
@[expose]
def tropDet {n : ℕ} (M : Fin n → Fin n → ℤ) : WithTop ℤ :=
  Finset.univ.inf fun σ : Equiv.Perm (Fin n) ↦ ((∑ l : Fin n, M l (σ l) : ℤ) : WithTop ℤ)

/-- Definitional expansion of `tropDet`. -/
theorem tropDet_def {n : ℕ} (M : Fin n → Fin n → ℤ) :
    tropDet M =
      Finset.univ.inf fun σ : Equiv.Perm (Fin n) ↦ ((∑ l : Fin n, M l (σ l) : ℤ) : WithTop ℤ) :=
  rfl

/-- Weak tropical vanishing of the tropical determinant $\mathrm{tdet}(M)$: two distinct
permutations achieve the same permutation sum. -/
@[expose]
def TropDetWeaklyVanishes {n : ℕ} (M : Fin n → Fin n → ℤ) : Prop :=
  WeaklyVanishes (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ : Equiv.Perm (Fin n) ↦ ((∑ l : Fin n, M l (σ l) : ℤ) : WithTop ℤ))

/-- Definitional expansion of `TropDetWeaklyVanishes`. -/
theorem tropDetWeaklyVanishes_def {n : ℕ} (M : Fin n → Fin n → ℤ) :
    TropDetWeaklyVanishes M =
      WeaklyVanishes (Finset.univ : Finset (Equiv.Perm (Fin n)))
        (fun σ : Equiv.Perm (Fin n) ↦ ((∑ l : Fin n, M l (σ l) : ℤ) : WithTop ℤ)) :=
  rfl

/-- `¬ TropDetWeaklyVanishes M` iff the permutation sums `σ ↦ ∑ l, M l (σ l)` are pairwise
distinct. -/
theorem not_tropDetWeaklyVanishes_iff {n : ℕ} {M : Fin n → Fin n → ℤ} :
    ¬ TropDetWeaklyVanishes M ↔
      Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ ∑ l : Fin n, M l (σ l)) := by
  simp only [TropDetWeaklyVanishes, not_weaklyVanishes_iff_injOn]
  constructor
  · intro h σ₁ σ₂ heq
    dsimp only at heq
    exact h ⟨Finset.mem_univ σ₁, WithTop.coe_ne_top⟩
      ⟨Finset.mem_univ σ₂, WithTop.coe_ne_top⟩ (by dsimp only; rw [heq])
  · intro h σ₁ _ σ₂ _ heq
    exact h (WithTop.coe_eq_coe.mp heq)

/-- Every permutation in `Equiv.Perm (Fin 2)` is either `1` or `Equiv.swap 0 1`. -/
private lemma perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
  match h0 : σ 0, h1 : σ 1 with
  | 0, 1 => left; apply Equiv.ext; intro x; fin_cases x <;> simp [h0, h1]
  | 1, 0 => right; apply Equiv.ext; intro x; fin_cases x <;> simp [h0, h1]
  | 0, 0 => exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  | 1, 1 => exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

/-- The tropical determinant of a $2 \times 2$ matrix equals `min (a + d) (b + c)`. -/
@[simp]
theorem tropDet_two (a b c d : ℤ) :
    tropDet ![![a, b], ![c, d]] = min ((a + d : ℤ) : WithTop ℤ) ((b + c : ℤ) : WithTop ℤ) := by
  apply le_antisymm
  · exact le_min
      (le_trans (Finset.inf_le (Finset.mem_univ (1 : Equiv.Perm (Fin 2))))
        (by simp [Fin.sum_univ_two]))
      (le_trans (Finset.inf_le (Finset.mem_univ (Equiv.swap (0 : Fin 2) 1)))
        (by simp [Fin.sum_univ_two]))
  · refine Finset.le_inf fun σ _ ↦ ?_
    rcases perm_fin_two_cases σ with rfl | rfl
    · exact le_trans (min_le_left _ _) (by simp [Fin.sum_univ_two])
    · exact le_trans (min_le_right _ _) (by simp [Fin.sum_univ_two])

/-- Weak vanishing of a $2 \times 2$ tropical determinant is equivalent to $a + d = b + c$. -/
@[simp]
theorem tropDetWeaklyVanishes_two_iff (a b c d : ℤ) :
    TropDetWeaklyVanishes ![![a, b], ![c, d]] ↔ a + d = b + c := by
  have hswap_ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 :=
    fun h ↦ absurd (Equiv.congr_fun h 0) (by decide)
  constructor
  · rintro ⟨σ₁, _, σ₂, _, h12, _, heq⟩
    have heq' := WithTop.coe_eq_coe.mp heq
    rcases perm_fin_two_cases σ₁ with rfl | rfl <;>
    rcases perm_fin_two_cases σ₂ with rfl | rfl
    · exact (h12 rfl).elim
    · simpa [Fin.sum_univ_two] using heq'
    · simpa [Fin.sum_univ_two] using heq'.symm
    · exact (h12 rfl).elim
  · intro heq
    refine ⟨1, Finset.mem_univ _, Equiv.swap 0 1, Finset.mem_univ _, hswap_ne,
      WithTop.coe_ne_top, ?_⟩
    simp [Fin.sum_univ_two, heq]

/-- Characterization of system genericity via non-weak-vanishing of the $n \times n$ and
$2 \times 2$ tropical determinants. -/
theorem sysIsGeneric_iff_tropDet {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k} :
    SysIsGeneric sys ↔
      ¬ TropDetWeaklyVanishes (fun l j ↦ evalA (sys l) j (k j)) ∧
      ∀ ⦃l₁ l₂ : Fin n⦄, l₁ ≠ l₂ →
        ∀ (j j₁ j₂ : Fin n) (α : Fin (k j₁)) (β : Fin (k j₂)),
          ¬ TropDetWeaklyVanishes
              ![![evalA (sys l₁) j (k j), evalA (sys l₁) j₁ α.1],
                ![evalA (sys l₂) j (k j), evalA (sys l₂) j₂ β.1]] := by
  rw [sysIsGeneric_def, not_tropDetWeaklyVanishes_iff]
  simp only [tropDetWeaklyVanishes_two_iff]
  exact and_congr Iff.rfl ⟨fun h _ _ hne j j₁ j₂ α β heq ↦ h hne j j₁ j₂ α β (by omega),
    fun h _ _ hne j j₁ j₂ α β heq ↦ h hne j j₁ j₂ α β (by omega)⟩

end TropicalDeterminant

/-! ### Existence of regular strongly-generic systems and lower-bound witnesses -/

section Existence

/-- Cyclic successor on `Fin n`: $l \mapsto (l + 1) \bmod n$. -/
@[expose]
def cycNext {n : ℕ} (l : Fin n) : Fin n :=
  ⟨(l.1 + 1) % n, Nat.mod_lt _ (Fin.pos l)⟩

/-- Value of `cycNext l`. -/
@[simp, grind =]
theorem cycNext_val {n : ℕ} (l : Fin n) : (cycNext l).1 = (l.1 + 1) % n := rfl

/-- For $n \ge 2$, `cycNext l ≠ l`. -/
theorem cycNext_ne_self {n : ℕ} (hn : 2 ≤ n) (l : Fin n) : cycNext l ≠ l := fun h ↦ by
  have hval : (l.1 + 1) % n = l.1 := congr_arg Fin.val h
  by_cases hlt : l.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [show l.1 + 1 = n by omega, Nat.mod_self] at hval; omega

/-- `cycNext` is injective on `Fin n`. -/
theorem cycNext_injective {n : ℕ} : Function.Injective (@cycNext n) := fun a b hab ↦ by
  have hval : (a.1 + 1) % n = (b.1 + 1) % n := congr_arg Fin.val hab
  ext
  by_cases ha : a.1 + 1 < n <;> by_cases hb : b.1 + 1 < n
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
  · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = n by omega, Nat.mod_self] at hval; omega
  · rw [show a.1 + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hval; omega
  · omega

/-- The cyclic coefficient inequalities characterizing lower-bound witness systems. -/
@[expose]
def SysSatisfiesLowerIneqs {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) : Prop :=
  (∀ (l : Fin n) (i : Fin (k l)), sys l l i.succ ≤ sys l l i.castSucc - 1) ∧
  (∀ (l : Fin n) (i : Fin (k (cycNext l))),
    sys l (cycNext l) i.succ ≥ sys l (cycNext l) i.castSucc + 1) ∧
  (∀ (l : Fin n),
    sys l l ⟨0, Nat.zero_lt_succ _⟩ < sys l (cycNext l) ⟨0, Nat.zero_lt_succ _⟩) ∧
  (∀ (l j : Fin n), j ≠ l → j ≠ cycNext l → ∀ i : Fin (k j + 1),
    sys l j i > sys l (cycNext l) ⟨k (cycNext l), Nat.lt_succ_self _⟩ + (k j : ℤ))

/-- Definitional expansion of `SysSatisfiesLowerIneqs`. -/
theorem sysSatisfiesLowerIneqs_def {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) :
    SysSatisfiesLowerIneqs sys ↔
      (∀ (l : Fin n) (i : Fin (k l)), sys l l i.succ ≤ sys l l i.castSucc - 1) ∧
      (∀ (l : Fin n) (i : Fin (k (cycNext l))),
        sys l (cycNext l) i.succ ≥ sys l (cycNext l) i.castSucc + 1) ∧
      (∀ (l : Fin n),
        sys l l ⟨0, Nat.zero_lt_succ _⟩ < sys l (cycNext l) ⟨0, Nat.zero_lt_succ _⟩) ∧
      (∀ (l j : Fin n), j ≠ l → j ≠ cycNext l → ∀ i : Fin (k j + 1),
        sys l j i > sys l (cycNext l) ⟨k (cycNext l), Nat.lt_succ_self _⟩ + (k j : ℤ)) :=
  Iff.rfl

private lemma sub_strictAnti_of_step_le {m : ℕ} {P : TLDE1 m}
    (hstep : ∀ i : Fin m, P i.succ ≤ P i.castSucc - 1) {a b : Fin (m + 1)} (hab : a.1 < b.1) :
    P b - (b.1 : ℤ) < P a - (a.1 : ℤ) := by
  have hind : ∀ (d : ℕ) (hd : a.1 + d + 1 ≤ m),
      P ⟨a.1 + d + 1, by omega⟩ - ((a.1 + d + 1 : ℕ) : ℤ) < P a - (a.1 : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hs := hstep ⟨a.1, by omega⟩
      have h1 : (⟨a.1, by omega⟩ : Fin m).succ = ⟨a.1 + 0 + 1, by omega⟩ := Fin.ext (by simp)
      have h2 : (⟨a.1, by omega⟩ : Fin m).castSucc = a := Fin.ext rfl
      rw [h1, h2] at hs; omega
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hs := hstep ⟨a.1 + d + 1, by omega⟩
      have h1 : (⟨a.1 + d + 1, by omega⟩ : Fin m).succ =
          ⟨a.1 + (d + 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      have h2 : (⟨a.1 + d + 1, by omega⟩ : Fin m).castSucc =
          ⟨a.1 + d + 1, by omega⟩ := Fin.ext rfl
      rw [h1, h2] at hs; omega
  have hb_eq : b = ⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
  have hlt := hind (b.1 - a.1 - 1) (by omega)
  rw [← hb_eq] at hlt
  have hval : (a.1 + (b.1 - a.1 - 1) + 1 : ℕ) = b.1 := by omega
  rw [hval] at hlt; exact hlt

private lemma evalA1_and_regular_of_step_le {m : ℕ} {P : TLDE1 m}
    (hstep : ∀ i : Fin m, P i.succ ≤ P i.castSucc - 1) (α : Fin (m + 1)) :
    evalA1 P α.1 = P α ∧ ¬ IsInHyperplaneA1 P α.1 := by
  have heval : evalA1 P α.1 = P α := by
    apply le_antisymm (by simpa using evalA1_le P α le_rfl)
    refine le_evalA1_iff.mpr fun i hi ↦ ?_
    rcases lt_or_eq_of_le hi with hlt | heq
    · have := sub_strictAnti_of_step_le hstep hlt; omega
    · obtain rfl : i = α := Fin.ext heq; omega
  refine ⟨heval, fun hhyp ↦ ?_⟩
  obtain ⟨i₁, i₂, h12, hi₁, hi₂, h1, h2⟩ := isInHyperplaneA1_iff.mp hhyp
  rw [heval] at h1 h2
  have huniq : ∀ i : Fin (m + 1), i.1 ≤ α.1 → P i + (α.1 : ℤ) - (i.1 : ℤ) = P α → i = α :=
    fun i hi heq ↦ by
      by_contra hne
      have := sub_strictAnti_of_step_le hstep (lt_of_le_of_ne hi fun h ↦ hne (Fin.ext h))
      omega
  exact h12 ((huniq i₁ hi₁ h1).trans (huniq i₂ hi₂ h2).symm)

private lemma evalA1_and_regular_of_affine_two {m : ℕ} {P : TLDE1 m} {c : ℤ}
    (hP : ∀ i : Fin (m + 1), P i = c + 2 * (i.1 : ℤ)) (α : Fin (m + 1)) :
    evalA1 P α.1 = c + (α.1 : ℤ) ∧ ¬ IsInHyperplaneA1 P α.1 := by
  have heval : evalA1 P α.1 = c + (α.1 : ℤ) := by
    apply le_antisymm
    · have h0 := evalA1_le P ⟨0, Nat.zero_lt_succ m⟩ (Nat.zero_le α.1)
      rw [hP ⟨0, Nat.zero_lt_succ m⟩] at h0; simpa using h0
    · exact le_evalA1_iff.mpr fun i _ ↦ by rw [hP i]; omega
  refine ⟨heval, fun hhyp ↦ ?_⟩
  obtain ⟨i₁, i₂, h12, _, _, h1, h2⟩ := isInHyperplaneA1_iff.mp hhyp
  rw [heval, hP i₁] at h1; rw [heval, hP i₂] at h2
  exact h12 (Fin.ext (by omega))

private lemma sum_Ico_pow_le {B : ℤ} (hB : 2 ≤ B) {m : ℕ} (hm : 1 ≤ m) :
    (B - 1) + ∑ r ∈ Finset.Ico 1 m, B ^ r ≤ B ^ m - 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have hpow_nonneg : 0 ≤ B ^ (1 + d) := pow_nonneg (by omega) _
    have hmul : 2 * B ^ (1 + d) ≤ B ^ (1 + d + 1) := by rw [pow_succ']; nlinarith
    have h1 := ih (by omega)
    linarith

private lemma dominant_pow_ne_zero {B : ℤ} (hB : 2 ≤ B) {m : ℕ} (hm : 1 ≤ m)
    {C : ℤ} (hC : |C| < B) {c : ℕ → ℤ} (hc0 : c 0 = 0)
    (hcle : ∀ r < m, |c r| ≤ 1) (hcm : |c m| = 1) :
    C + ∑ r ∈ Finset.range (m + 1), c r * B ^ r ≠ 0 := by
  have hsplit : ∑ r ∈ Finset.range (m + 1), c r * B ^ r =
      (∑ r ∈ Finset.Ico 1 m, c r * B ^ r) + c m * B ^ m := by
    rw [Finset.sum_range_succ]
    congr 1
    have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), hc0, zero_mul, zero_add]
  rw [hsplit, ← add_assoc]
  have hBpos : 0 ≤ B := by omega
  have hlow_abs : |C + ∑ r ∈ Finset.Ico 1 m, c r * B ^ r| ≤
      (B - 1) + ∑ r ∈ Finset.Ico 1 m, B ^ r :=
    calc |C + ∑ r ∈ Finset.Ico 1 m, c r * B ^ r|
        ≤ |C| + |∑ r ∈ Finset.Ico 1 m, c r * B ^ r| := abs_add_le _ _
      _ ≤ (B - 1) + ∑ r ∈ Finset.Ico 1 m, |c r * B ^ r| :=
          add_le_add (by omega) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (B - 1) + ∑ r ∈ Finset.Ico 1 m, B ^ r :=
          add_le_add_right (Finset.sum_le_sum fun r hr ↦ by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hBpos r)]
            have hcr := hcle r (Finset.mem_Ico.mp hr).2
            have hpow := pow_nonneg hBpos r
            nlinarith) _
  have hbound : |C + ∑ r ∈ Finset.Ico 1 m, c r * B ^ r| < B ^ m :=
    lt_of_le_of_lt (le_trans hlow_abs (sum_Ico_pow_le hB hm)) (by omega)
  have hdom : |c m * B ^ m| = B ^ m := by
    rw [abs_mul, hcm, one_mul, abs_of_nonneg (pow_nonneg hBpos m)]
  intro heq
  have habs : |C + ∑ r ∈ Finset.Ico 1 m, c r * B ^ r| = |c m * B ^ m| := by
    rw [show C + ∑ r ∈ Finset.Ico 1 m, c r * B ^ r = -(c m * B ^ m) by omega, abs_neg]
  rw [hdom] at habs; omega

private def lowerBase {n : ℕ} (k : Fin n → ℕ) : ℤ :=
  4 * (n : ℤ) + 4 * (∑ j : Fin n, (k j : ℤ)) + 10

private def lowerExp {n : ℕ} (k : Fin n → ℕ) (l j : Fin n) (i : ℕ) : ℕ :=
  let M := Finset.univ.sup k + 1
  if j = l then 1 + l.1 * M + i
  else if j = cycNext l then 1 + n * M + l.1
  else 1 + n * M + n + (l.1 * n + j.1) * M + (k j - i)

private def lowerSign {n : ℕ} (l j : Fin n) : ℤ :=
  if j = l then -1 else 1

private def lowerConst {n : ℕ} (l j : Fin n) (α : ℕ) : ℤ :=
  if j = cycNext l then (α : ℤ) else 0

private def lowerSys {n : ℕ} (k : Fin n → ℕ) : TLDESystem n k :=
  fun l j i ↦
    if j = l then -(lowerBase k ^ lowerExp k l j i.1)
    else if j = cycNext l then lowerBase k ^ lowerExp k l j i.1 + 2 * (i.1 : ℤ)
    else lowerBase k ^ lowerExp k l j i.1

private lemma lowerBase_ge {n : ℕ} (k : Fin n → ℕ) : 10 ≤ lowerBase k := by
  have : (0 : ℤ) ≤ ∑ j : Fin n, (k j : ℤ) := Finset.sum_nonneg fun j _ ↦ Int.natCast_nonneg _
  unfold lowerBase; omega

private lemma lowerExp_pos {n : ℕ} (k : Fin n → ℕ) (l j : Fin n) (i : ℕ) :
    1 ≤ lowerExp k l j i := by
  simp only [lowerExp]; split_ifs <;> omega

private lemma mixed_radix_eq {M a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (heq : a₁ * M + b₁ = a₂ * M + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right M hlt; nlinarith
    · have := Nat.mul_le_mul_right M hgt; nlinarith
  exact ⟨ha, by subst ha; omega⟩

private lemma lowerExp_eq_iff {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℕ)
    {l₁ j₁ l₂ j₂ : Fin n} {i₁ i₂ : ℕ} (hi₁ : i₁ ≤ k j₁) (hi₂ : i₂ ≤ k j₂) :
    lowerExp k l₁ j₁ i₁ = lowerExp k l₂ j₂ i₂ ↔
      l₁ = l₂ ∧ j₁ = j₂ ∧ (j₁ = cycNext l₁ ∨ i₁ = i₂) := by
  set M := Finset.univ.sup k + 1 with hM_def
  have hleM : ∀ j : Fin n, k j < M := fun j ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := k) (Finset.mem_univ j))
  have hblk1 : ∀ (l : Fin n) (i : ℕ), i ≤ k l → 1 + l.1 * M + i < 1 + n * M := fun l i hi ↦ by
    have hmul : (l.1 + 1) * M ≤ n * M := Nat.mul_le_mul_right M l.2
    have := hleM l; nlinarith
  constructor
  · intro heq
    by_cases hj1 : j₁ = l₁ <;> by_cases hj2 : j₂ = l₂
    · simp only [lowerExp, hj1, hj2, ite_true, ← hM_def] at heq
      have hmr := mixed_radix_eq (a₁ := l₁.1) (b₁ := i₁) (a₂ := l₂.1) (b₂ := i₂)
        (lt_of_le_of_lt (hj1 ▸ hi₁) (hleM l₁))
        (lt_of_le_of_lt (hj2 ▸ hi₂) (hleM l₂)) (by omega)
      have hl : l₁ = l₂ := Fin.ext hmr.1
      exact ⟨hl, by rw [hj1, hj2, hl], Or.inr hmr.2⟩
    · simp only [lowerExp, hj1, hj2, ite_true, ite_false, ← hM_def] at heq
      have hlt := hblk1 l₁ i₁ (hj1 ▸ hi₁)
      split_ifs at heq <;> omega
    · simp only [lowerExp, hj1, hj2, ite_true, ite_false, ← hM_def] at heq
      have hlt := hblk1 l₂ i₂ (hj2 ▸ hi₂)
      split_ifs at heq <;> omega
    · by_cases hc1 : j₁ = cycNext l₁ <;> by_cases hc2 : j₂ = cycNext l₂
      · simp only [lowerExp, hc1, hc2, cycNext_ne_self hn l₁, cycNext_ne_self hn l₂,
          ite_false, ite_true, ← hM_def] at heq
        have hl : l₁ = l₂ := Fin.ext (by omega)
        exact ⟨hl, by rw [hc1, hc2, hl], Or.inl hc1⟩
      · simp only [lowerExp, hc1, cycNext_ne_self hn l₁, hj2, hc2,
          ite_false, ite_true, ← hM_def] at heq; omega
      · simp only [lowerExp, hj1, hc1, hc2, cycNext_ne_self hn l₂,
          ite_false, ite_true, ← hM_def] at heq; omega
      · simp only [lowerExp, hj1, hj2, hc1, hc2, ite_false, ← hM_def] at heq
        have hmr1 := mixed_radix_eq
          (a₁ := l₁.1 * n + j₁.1) (b₁ := k j₁ - i₁)
          (a₂ := l₂.1 * n + j₂.1) (b₂ := k j₂ - i₂)
          (lt_of_le_of_lt (Nat.sub_le _ _) (hleM j₁))
          (lt_of_le_of_lt (Nat.sub_le _ _) (hleM j₂)) (by omega)
        have hmr2 := mixed_radix_eq j₁.2 j₂.2 hmr1.1
        have hl : l₁ = l₂ := Fin.ext hmr2.1
        have hj : j₁ = j₂ := Fin.ext hmr2.2
        subst hl; subst hj
        exact ⟨rfl, rfl, Or.inr (by omega)⟩
  · rintro ⟨rfl, rfl, hcyc | rfl⟩
    · simp [lowerExp, hcyc, cycNext_ne_self hn l₁]
    · rfl

private lemma evalA_and_regular_lowerSys {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℕ)
    (l j : Fin n) (α : Fin (k j + 1)) :
    evalA (lowerSys k l) j α.1 =
      lowerSign l j * lowerBase k ^ lowerExp k l j α.1 + lowerConst l j α.1 ∧
    ¬ IsInHyperplaneA1 (lowerSys k l j) α.1 := by
  have hB : 2 ≤ lowerBase k := le_trans (by decide) (lowerBase_ge k)
  have hpow_step : ∀ r₁ r₂ : ℕ, r₁ < r₂ → lowerBase k ^ r₁ + 1 ≤ lowerBase k ^ r₂ :=
    fun r₁ r₂ hlt ↦ by
      have h1 : 1 ≤ lowerBase k ^ r₁ := one_le_pow₀ (by omega)
      have h2 := pow_le_pow_right₀ (by omega : 1 ≤ lowerBase k) hlt
      rw [pow_succ'] at h2; nlinarith
  by_cases hjl : j = l
  · subst hjl
    have hstep : ∀ i : Fin (k j), lowerSys k j j i.succ ≤ lowerSys k j j i.castSucc - 1 :=
      fun i ↦ by
        simp only [lowerSys, ite_true]
        have := hpow_step _ _ (show lowerExp k j j i.castSucc.1 < lowerExp k j j i.succ.1 by
          simp [lowerExp])
        omega
    obtain ⟨heval, hreg⟩ := evalA1_and_regular_of_step_le hstep α
    refine ⟨?_, hreg⟩
    rw [evalA_eq_evalA1, heval]
    simp [lowerSys, lowerSign, lowerConst, (cycNext_ne_self hn j).symm]
  · by_cases hjc : j = cycNext l
    · subst hjc
      have hP : ∀ i : Fin (k (cycNext l) + 1),
          lowerSys k l (cycNext l) i =
            lowerBase k ^ lowerExp k l (cycNext l) α.1 + 2 * (i.1 : ℤ) := fun i ↦ by
        simp [lowerSys, lowerExp, cycNext_ne_self hn l]
      obtain ⟨heval, hreg⟩ := evalA1_and_regular_of_affine_two hP α
      refine ⟨?_, hreg⟩
      rw [evalA_eq_evalA1, heval]
      simp [lowerSign, lowerConst, cycNext_ne_self hn l]
    · have hstep : ∀ i : Fin (k j), lowerSys k l j i.succ ≤ lowerSys k l j i.castSucc - 1 :=
        fun i ↦ by
          simp only [lowerSys, hjl, hjc, ite_false]
          have hlt : lowerExp k l j i.succ.1 < lowerExp k l j i.castSucc.1 := by
            simp only [lowerExp, hjl, hjc, ite_false, Fin.val_succ, Fin.val_castSucc]; omega
          have := hpow_step _ _ hlt; omega
      obtain ⟨heval, hreg⟩ := evalA1_and_regular_of_step_le hstep α
      refine ⟨?_, hreg⟩
      rw [evalA_eq_evalA1, heval]
      simp [lowerSys, lowerSign, lowerConst, hjl, hjc]

/-- Master non-vanishing lemma for paired differences across distinct equations of `lowerSys`. -/
private lemma lowerSys_paired_sum_ne_zero {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℕ)
    {ι : Type*} [Fintype ι] (l : ι → Fin n) (hl : Function.Injective l)
    (a b : ι → Fin n) (p q : ι → ℕ) (hp : ∀ s, p s ≤ k (a s)) (hq : ∀ s, q s ≤ k (b s))
    (hdiff : ∃ s₀ : ι, lowerExp k (l s₀) (a s₀) (p s₀) ≠ lowerExp k (l s₀) (b s₀) (q s₀)) :
    ∑ s : ι, (evalA (lowerSys k (l s)) (a s) (p s) -
      evalA (lowerSys k (l s)) (b s) (q s)) ≠ 0 := by
  classical
  let B := lowerBase k
  let eA : ι → ℕ := fun s ↦ lowerExp k (l s) (a s) (p s)
  let eB : ι → ℕ := fun s ↦ lowerExp k (l s) (b s) (q s)
  let coeff : ℕ → ℤ := fun e ↦
    ∑ s : ι, ((if eA s = e then lowerSign (l s) (a s) else 0) -
      (if eB s = e then lowerSign (l s) (b s) else 0))
  let C : ℤ := ∑ s : ι, (lowerConst (l s) (a s) (p s) - lowerConst (l s) (b s) (q s))
  have he_inj : ∀ {s₁ s₂ j₁ j₂ i₁ i₂}, i₁ ≤ k j₁ → i₂ ≤ k j₂ →
      lowerExp k (l s₁) j₁ i₁ = lowerExp k (l s₂) j₂ i₂ → s₁ = s₂ :=
    fun h1 h2 h ↦ hl ((lowerExp_eq_iff hn k h1 h2).mp h).1
  have hcoeff_le : ∀ e : ℕ, |coeff e| ≤ 1 := fun e ↦ by
    by_cases hex : ∃ s : ι, eA s = e ∨ eB s = e
    · obtain ⟨s, hs⟩ := hex
      have hother : ∀ s' ∈ (Finset.univ : Finset ι), s' ≠ s →
          (if eA s' = e then lowerSign (l s') (a s') else 0) -
            (if eB s' = e then lowerSign (l s') (b s') else 0) = 0 := fun s' _ hne ↦ by
        have h1 : eA s' ≠ e := fun h ↦ hne (by
          rcases hs with hA | hB
          · exact he_inj (hp s') (hp s) (h.trans hA.symm)
          · exact he_inj (hp s') (hq s) (h.trans hB.symm))
        have h2 : eB s' ≠ e := fun h ↦ hne (by
          rcases hs with hA | hB
          · exact he_inj (hq s') (hp s) (h.trans hA.symm)
          · exact he_inj (hq s') (hq s) (h.trans hB.symm))
        simp [h1, h2]
      rw [show coeff e = (if eA s = e then lowerSign (l s) (a s) else 0) -
          (if eB s = e then lowerSign (l s) (b s) else 0) from
        Finset.sum_eq_single s hother (fun h ↦ (h (Finset.mem_univ s)).elim)]
      by_cases hA : eA s = e <;> by_cases hB : eB s = e
      · have hab : a s = b s := ((lowerExp_eq_iff hn k (hp s) (hq s)).mp (hA.trans hB.symm)).2.1
        simp [hA, hB, hab]
      · simp only [hA, hB, ite_true, ite_false, sub_zero, lowerSign]; split_ifs <;> decide
      · simp only [hA, hB, ite_false, ite_true, zero_sub, abs_neg, lowerSign]; split_ifs <;> decide
      · simp [hA, hB]
    · push Not at hex
      have h0 : coeff e = 0 := Finset.sum_eq_zero fun s _ ↦ by simp [(hex s).1, (hex s).2]
      simp [h0]
  obtain ⟨s₀, hs₀⟩ := hdiff
  change eA s₀ ≠ eB s₀ at hs₀
  have hcoeff_s₀ : coeff (eA s₀) ≠ 0 := by
    have hother : ∀ s' ∈ (Finset.univ : Finset ι), s' ≠ s₀ →
        (if eA s' = eA s₀ then lowerSign (l s') (a s') else 0) -
          (if eB s' = eA s₀ then lowerSign (l s') (b s') else 0) = 0 := fun s' _ hne ↦ by
      have h1 : eA s' ≠ eA s₀ := fun h ↦ hne (he_inj (hp s') (hp s₀) h)
      have h2 : eB s' ≠ eA s₀ := fun h ↦ hne (he_inj (hq s') (hp s₀) h)
      simp [h1, h2]
    have hval : coeff (eA s₀) = lowerSign (l s₀) (a s₀) := by
      have hsum := Finset.sum_eq_single s₀ hother (fun h ↦ (h (Finset.mem_univ s₀)).elim)
      simpa [coeff, Ne.symm hs₀] using hsum
    rw [hval]; unfold lowerSign; split_ifs <;> decide
  let E_all : Finset ℕ := Finset.univ.image eA ∪ Finset.univ.image eB
  let E_nz : Finset ℕ := E_all.filter (fun e ↦ coeff e ≠ 0)
  have hs₀_mem : eA s₀ ∈ E_nz := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem eA (Finset.mem_univ s₀)), hcoeff_s₀⟩
  let m : ℕ := E_nz.max' ⟨eA s₀, hs₀_mem⟩
  have hm_nz : coeff m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem E_nz _)).2
  have hcoeff0 : coeff 0 = 0 := Finset.sum_eq_zero fun s _ ↦ by
    have h1 : eA s ≠ 0 := Nat.ne_of_gt (lowerExp_pos k (l s) (a s) (p s))
    have h2 : eB s ≠ 0 := Nat.ne_of_gt (lowerExp_pos k (l s) (b s) (q s))
    simp [h1, h2]
  have hm_pos : 1 ≤ m := by
    by_contra hlt; exact hm_nz (show m = 0 by omega ▸ hcoeff0)
  have hcm : |coeff m| = 1 := by
    have := hcoeff_le m; have := abs_pos.mpr hm_nz; omega
  have hC_bound : |C| < B := by
    have hconst : ∀ s : ι,
        |lowerConst (l s) (a s) (p s) - lowerConst (l s) (b s) (q s)| ≤
          2 * (k (cycNext (l s)) : ℤ) := fun s ↦ by
      have hle : ∀ (j : Fin n) (x : ℕ), x ≤ k j →
          |lowerConst (l s) j x| ≤ (k (cycNext (l s)) : ℤ) := fun j x hx ↦ by
        unfold lowerConst; split_ifs with h
        · rw [abs_of_nonneg (Int.natCast_nonneg _), ← h]; exact Int.ofNat_le.mpr hx
        · simp
      calc |lowerConst (l s) (a s) (p s) - lowerConst (l s) (b s) (q s)|
          ≤ |lowerConst (l s) (a s) (p s)| + |lowerConst (l s) (b s) (q s)| := abs_sub _ _
        _ ≤ 2 * (k (cycNext (l s)) : ℤ) := by
            have := hle (a s) (p s) (hp s); have := hle (b s) (q s) (hq s); omega
    have hinj : Function.Injective (fun s : ι ↦ cycNext (l s)) := cycNext_injective.comp hl
    have hsum_le : ∑ s : ι, (k (cycNext (l s)) : ℤ) ≤ ∑ j : Fin n, (k j : ℤ) := by
      rw [← Finset.sum_image (f := fun j : Fin n ↦ (k j : ℤ))
        (g := fun s : ι ↦ cycNext (l s)) (fun _ _ _ _ h ↦ hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ Int.natCast_nonneg _
    have hC_le : |C| ≤ 2 * ∑ j : Fin n, (k j : ℤ) :=
      calc |C| ≤ ∑ s : ι, |lowerConst (l s) (a s) (p s) - lowerConst (l s) (b s) (q s)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : ι, 2 * (k (cycNext (l s)) : ℤ) := Finset.sum_le_sum fun s _ ↦ hconst s
        _ = 2 * ∑ s : ι, (k (cycNext (l s)) : ℤ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ j : Fin n, (k j : ℤ) := by linarith
    have : (0 : ℤ) ≤ ∑ j : Fin n, (k j : ℤ) := Finset.sum_nonneg fun j _ ↦ Int.natCast_nonneg _
    unfold B lowerBase; omega
  have hsum_eq : ∑ s : ι, (evalA (lowerSys k (l s)) (a s) (p s) -
      evalA (lowerSys k (l s)) (b s) (q s)) =
      C + ∑ e ∈ Finset.range (m + 1), coeff e * B ^ e := by
    have hterm : ∀ s : ι,
        evalA (lowerSys k (l s)) (a s) (p s) - evalA (lowerSys k (l s)) (b s) (q s) =
          (lowerConst (l s) (a s) (p s) - lowerConst (l s) (b s) (q s)) +
            (lowerSign (l s) (a s) * B ^ eA s - lowerSign (l s) (b s) * B ^ eB s) := fun s ↦ by
      have h1 := (evalA_and_regular_lowerSys hn k (l s) (a s) ⟨p s, Nat.lt_succ_of_le (hp s)⟩).1
      have h2 := (evalA_and_regular_lowerSys hn k (l s) (b s) ⟨q s, Nat.lt_succ_of_le (hq s)⟩).1
      dsimp only [B, eA, eB] at h1 h2 ⊢; omega
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    let N := max (m + 1) (E_all.sup id + 1)
    have hA_lt : ∀ s : ι, eA s ∈ Finset.range N := fun s ↦ Finset.mem_range.mpr (by
      have : eA s ≤ E_all.sup id := Finset.le_sup (s := E_all) (f := id)
        (Finset.mem_union_left (Finset.image eB Finset.univ)
          (Finset.mem_image_of_mem eA (Finset.mem_univ s)))
      omega)
    have hB_lt : ∀ s : ι, eB s ∈ Finset.range N := fun s ↦ Finset.mem_range.mpr (by
      have : eB s ≤ E_all.sup id := Finset.le_sup (s := E_all) (f := id)
        (Finset.mem_union_right (Finset.image eA Finset.univ)
          (Finset.mem_image_of_mem eB (Finset.mem_univ s)))
      omega)
    have hswap : ∑ s : ι, (lowerSign (l s) (a s) * B ^ eA s - lowerSign (l s) (b s) * B ^ eB s) =
        ∑ e ∈ Finset.range N, coeff e * B ^ e := by
      simp_rw [coeff, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, hA_lt s, hB_lt s, ite_true]
    rw [hswap]
    symm
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun e _ hnot ↦ ?_
    have hgt : m < e := by rw [Finset.mem_range] at hnot; omega
    have hcz : coeff e = 0 := by
      by_contra hnz
      have he_all : e ∈ E_all := by
        by_contra hna
        exact hnz (Finset.sum_eq_zero fun s _ ↦ by
          have h1 : eA s ≠ e := fun h ↦ hna (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, h⟩))
          have h2 : eB s ≠ e := fun h ↦ hna (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, h⟩))
          simp [h1, h2])
      have := Finset.le_max' E_nz e (Finset.mem_filter.mpr ⟨he_all, hnz⟩); omega
    simp [hcz]
  rw [hsum_eq]
  exact dominant_pow_ne_zero (le_trans (by decide) (lowerBase_ge k)) hm_pos hC_bound
    hcoeff0 (fun r _ ↦ hcoeff_le r) hcm

/-- Existence of a regular, strongly-generic square system satisfying the cyclic lower-bound
coefficient inequalities for every $n \ge 2$ and positive order vector $\mathbf{k}$. -/
theorem exists_sys_regular_stronglyGeneric_lower {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    (_hk : ∀ j, 1 ≤ k j) :
    ∃ sys : TLDESystem n k,
      SysIsRegular sys ∧ SysIsStronglyGeneric sys ∧ SysSatisfiesLowerIneqs sys := by
  refine ⟨lowerSys k, ?_, ?_, ?_⟩
  · intro l
    rw [isRegular_iff]
    refine ⟨fun j α ↦ (evalA_and_regular_lowerSys hn k l j α).2, fun x₁ x₂ heq ↦ ?_⟩
    dsimp only at heq
    by_contra hne
    by_cases hsame : x₁.1 = cycNext l ∧ x₂.1 = cycNext l
    · rcases x₁ with ⟨j₁, α₁⟩; rcases x₂ with ⟨j₂, α₂⟩
      dsimp only at hsame heq hne; rcases hsame with ⟨rfl, rfl⟩
      have h1 := (evalA_and_regular_lowerSys hn k l (cycNext l) ⟨α₁.1, Nat.lt_succ_of_lt α₁.2⟩).1
      have h2 := (evalA_and_regular_lowerSys hn k l (cycNext l) ⟨α₂.1, Nat.lt_succ_of_lt α₂.2⟩).1
      have hexp : lowerExp k l (cycNext l) α₁.1 = lowerExp k l (cycNext l) α₂.1 := by
        simp [lowerExp, cycNext_ne_self hn l]
      rw [h1, h2, hexp] at heq
      simp only [lowerConst, ite_true] at heq
      have hα : α₁.1 = α₂.1 := by omega
      exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hα)))
    · have hexp_ne : lowerExp k l x₁.1 x₁.2.1 ≠ lowerExp k l x₂.1 x₂.2.1 := fun hexp ↦ by
        obtain ⟨_, hj, hcyc | hi⟩ := (lowerExp_eq_iff hn k x₁.2.2.le x₂.2.2.le).mp hexp
        · exact hsame ⟨hcyc, hj.symm.trans hcyc⟩
        · rcases x₁ with ⟨j₁, α₁⟩; rcases x₂ with ⟨j₂, α₂⟩
          dsimp only at hj hi hne; subst hj
          exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
      have hnz := lowerSys_paired_sum_ne_zero hn k (ι := Fin 1)
        (fun _ ↦ l) (fun _ _ _ ↦ Subsingleton.elim _ _)
        (fun _ ↦ x₁.1) (fun _ ↦ x₂.1) (fun _ ↦ x₁.2.1) (fun _ ↦ x₂.2.1)
        (fun _ ↦ x₁.2.2.le) (fun _ ↦ x₂.2.2.le) ⟨0, hexp_ne⟩
      simp only [Fin.sum_univ_one] at hnz
      exact hnz (sub_eq_zero.mpr heq)
  · refine ⟨fun σ₁ σ₂ heq ↦ ?_, fun r hr l hl j hj j₁ j₂ α β ↦ ?_⟩
    · by_contra hne
      have hex : ∃ l : Fin n, σ₁ l ≠ σ₂ l := by
        by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
      obtain ⟨l₀, hl₀⟩ := hex
      have hnz := lowerSys_paired_sum_ne_zero hn k (ι := Fin n)
        id Function.injective_id σ₁ σ₂ (fun l ↦ k (σ₁ l)) (fun l ↦ k (σ₂ l))
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
        ⟨l₀, fun h ↦ hl₀ ((lowerExp_eq_iff hn k le_rfl le_rfl).mp h).2.1⟩
      rw [Finset.sum_sub_distrib] at hnz
      exact hnz (sub_eq_zero.mpr heq)
    · let a : Fin (r + 1) → Fin n := Fin.cases j₁ j
      let b : Fin (r + 1) → Fin n := Fin.lastCases j₂ j
      let p : Fin (r + 1) → ℕ := Fin.cases α.1 (fun t ↦ k (j t))
      let q : Fin (r + 1) → ℕ := Fin.lastCases β.1 (fun t ↦ k (j t))
      have hp : ∀ s, p s ≤ k (a s) :=
        Fin.cases (motive := fun s ↦ p s ≤ k (a s)) α.2.le (fun _ ↦ le_rfl)
      have hq : ∀ s, q s ≤ k (b s) := fun s ↦ by
        refine Fin.lastCases ?_ ?_ s
        · simp [q, b, β.2.le]
        · intro t; simp [q, b]
      have hregroup :
          evalA (lowerSys k (l 0)) j₁ α.1 - evalA (lowerSys k (l (Fin.last r))) j₂ β.1 +
            ∑ t : Fin r, (evalA (lowerSys k (l t.succ)) (j t) (k (j t)) -
              evalA (lowerSys k (l t.castSucc)) (j t) (k (j t))) =
          ∑ s : Fin (r + 1), (evalA (lowerSys k (l s)) (a s) (p s) -
            evalA (lowerSys k (l s)) (b s) (q s)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Fin.sum_univ_succ (f := fun s ↦ evalA (lowerSys k (l s)) (a s) (p s)),
          Fin.sum_univ_castSucc (f := fun s ↦ evalA (lowerSys k (l s)) (b s) (q s))]
        simp only [a, b, p, q, Fin.cases_zero, Fin.cases_succ,
          Fin.lastCases_last, Fin.lastCases_castSucc]
        omega
      rw [hregroup]
      apply lowerSys_paired_sum_ne_zero hn k l hl a b p q hp hq
      by_cases hr2 : 2 ≤ r
      · refine ⟨⟨1, by omega⟩, fun hexp ↦ ?_⟩
        have hab := ((lowerExp_eq_iff hn k (hp _) (hq _)).mp hexp).2.1
        have ha1 : a ⟨1, by omega⟩ = j ⟨0, by omega⟩ :=
          Fin.cases_succ (⟨0, by omega⟩ : Fin r)
        have hb1 : b ⟨1, by omega⟩ = j ⟨1, by omega⟩ :=
          Fin.lastCases_castSucc (⟨1, by omega⟩ : Fin r)
        rw [ha1, hb1] at hab
        have hval := congr_arg Fin.val (hj hab)
        dsimp only at hval
        omega
      · have hr1 : r = 1 := by omega
        subst hr1
        by_contra hall; push Not at hall
        have h0 := (lowerExp_eq_iff hn k (hp 0) (hq 0)).mp (hall 0)
        have h1 := (lowerExp_eq_iff hn k (hp (Fin.last 1)) (hq (Fin.last 1))).mp (hall (Fin.last 1))
        have h0_eq : a 0 = j₁ ∧ b 0 = j 0 ∧ p 0 = α.1 ∧ q 0 = k (j 0) :=
          ⟨Fin.cases_zero, Fin.lastCases_castSucc (0 : Fin 1),
            Fin.cases_zero, Fin.lastCases_castSucc (0 : Fin 1)⟩
        have h1_eq : a (Fin.last 1) = j 0 ∧ b (Fin.last 1) = j₂ ∧
            p (Fin.last 1) = k (j 0) ∧ q (Fin.last 1) = β.1 :=
          ⟨Fin.cases_succ (0 : Fin 1), Fin.lastCases_last,
            Fin.cases_succ (0 : Fin 1), Fin.lastCases_last⟩
        have hc0 : j 0 = cycNext (l 0) := by
          rcases h0.2.2 with hcyc | hi
          · rw [h0.2.1, h0_eq.2.1] at hcyc; exact hcyc
          · have hlt : α.1 < k (j 0) := (h0_eq.1.symm.trans (h0.2.1.trans h0_eq.2.1)) ▸ α.2
            omega
        have hc1 : j 0 = cycNext (l (Fin.last 1)) := by
          rcases h1.2.2 with hcyc | hi
          · rw [h1_eq.1] at hcyc; exact hcyc
          · have hlt : β.1 < k (j 0) := (h1_eq.2.1.symm.trans (h1.2.1.symm.trans h1_eq.1)) ▸ β.2
            omega
        exact absurd (congr_arg Fin.val (hl (cycNext_injective (hc0.symm.trans hc1)))) (by decide)
  · have hB : 2 ≤ lowerBase k := le_trans (by decide) (lowerBase_ge k)
    have hpow_step : ∀ r₁ r₂ : ℕ, r₁ < r₂ → lowerBase k ^ r₁ + 1 ≤ lowerBase k ^ r₂ :=
      fun r₁ r₂ hlt ↦ by
        have h1 : 1 ≤ lowerBase k ^ r₁ := one_le_pow₀ (by omega)
        have h2 := pow_le_pow_right₀ (by omega : 1 ≤ lowerBase k) hlt
        rw [pow_succ'] at h2; nlinarith
    refine ⟨fun l i ↦ ?_, fun l i ↦ ?_, fun l ↦ ?_, fun l j hjl hjc i ↦ ?_⟩
    · simp only [lowerSys, ite_true]
      have := hpow_step _ _ (show lowerExp k l l i.castSucc.1 < lowerExp k l l i.succ.1 by
        simp [lowerExp])
      omega
    · have hnc := cycNext_ne_self hn l
      simp only [lowerSys, lowerExp, hnc, ite_false, ite_true, Fin.val_succ, Fin.val_castSucc]
      omega
    · have hnc := cycNext_ne_self hn l
      simp only [lowerSys, hnc, ite_false, ite_true, Nat.cast_zero, mul_zero, add_zero]
      have h1 : 1 ≤ lowerBase k ^ lowerExp k l l 0 := one_le_pow₀ (by omega)
      have h2 : 1 ≤ lowerBase k ^ lowerExp k l (cycNext l) 0 := one_le_pow₀ (by omega)
      omega
    · have hnc := cycNext_ne_self hn l
      simp only [lowerSys, hjl, hjc, hnc, ite_false, ite_true]
      have hlt_exp : lowerExp k l (cycNext l) (k (cycNext l)) < lowerExp k l j i.1 := by
        simp only [lowerExp, hjl, hjc, hnc, ite_false, ite_true]; omega
      have hpow_ge := pow_le_pow_right₀ (by omega : 1 ≤ lowerBase k) hlt_exp
      rw [pow_succ'] at hpow_ge
      have hpow_geB : lowerBase k ≤ lowerBase k ^ lowerExp k l (cycNext l) (k (cycNext l)) := by
        calc lowerBase k = lowerBase k ^ 1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ (by omega) (lowerExp_pos k l (cycNext l) _)
      have hkj := Finset.single_le_sum (fun j' _ ↦ Int.natCast_nonneg (k j')) (Finset.mem_univ j)
      have hkcyc := Finset.single_le_sum (fun j' _ ↦ Int.natCast_nonneg (k j'))
        (Finset.mem_univ (cycNext l))
      have hsum_nn : (0 : ℤ) ≤ ∑ j' : Fin n, (k j' : ℤ) :=
        Finset.sum_nonneg fun j' _ ↦ Int.natCast_nonneg _
      have hsmall : 2 * (k (cycNext l) : ℤ) + (k j : ℤ) < lowerBase k := by
        unfold lowerBase; omega
      nlinarith

/-- Existence of a regular, strongly-generic square system for every $n \in \mathbb{N}$ and
positive order vector $\mathbf{k}$. -/
theorem exists_sys_regular_stronglyGeneric {n : ℕ} {k : Fin n → ℕ} (hk : ∀ j, 1 ≤ k j) :
    ∃ sys : TLDESystem n k, SysIsRegular sys ∧ SysIsStronglyGeneric sys := by
  match n with
  | 0 =>
    exact ⟨fun l ↦ l.elim0, fun l ↦ l.elim0,
      ⟨fun σ₁ σ₂ _ ↦ Subsingleton.elim σ₁ σ₂, fun _ _ l _ _ _ _ _ _ _ ↦ (l 0).elim0⟩⟩
  | 1 =>
    let sys : TLDESystem 1 k := fun _ _ i ↦ -(i.1 : ℤ)
    have hstep : ∀ (l j : Fin 1) (i : Fin (k j)), sys l j i.succ ≤ sys l j i.castSucc - 1 :=
      fun _ _ i ↦ by simp only [sys, Fin.val_succ, Fin.val_castSucc]; omega
    refine ⟨sys, fun l ↦ isRegular_iff.mpr ⟨fun j α ↦
        (evalA1_and_regular_of_step_le (hstep l j) α).2, fun x₁ x₂ heq ↦ ?_⟩,
      ⟨fun σ₁ σ₂ _ ↦ Subsingleton.elim σ₁ σ₂, fun r hr l hl _ _ _ _ _ _ ↦ ?_⟩⟩
    · dsimp only at heq
      have h1 := (evalA1_and_regular_of_step_le (hstep l x₁.1)
        ⟨x₁.2.1, Nat.lt_succ_of_lt x₁.2.2⟩).1
      have h2 := (evalA1_and_regular_of_step_le (hstep l x₂.1)
        ⟨x₂.2.1, Nat.lt_succ_of_lt x₂.2.2⟩).1
      rw [evalA_eq_evalA1, evalA_eq_evalA1, h1, h2] at heq
      rcases x₁ with ⟨j₁, α₁⟩; rcases x₂ with ⟨j₂, α₂⟩
      obtain rfl : j₁ = j₂ := Subsingleton.elim j₁ j₂
      simp only [sys] at heq
      have hα : α₁.1 = α₂.1 := by omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hα))
    · have : r + 1 ≤ 1 := by simpa using Fintype.card_le_of_injective l hl
      omega
  | n + 2 =>
    obtain ⟨sys, hreg, hgen, _⟩ := exists_sys_regular_stronglyGeneric_lower (n := n + 2)
      (by omega) hk
    exact ⟨sys, hreg, hgen⟩

end Existence

/-! ### High-variable tropical linear reduction, branching bounds, and homogeneous shift -/

section HighVariableReduction

/-- Coefficient $b_{l, j} = A_{k_j, j}(P_l) - k_j$ of the high variable $q_j$ in equation $l$. -/
@[expose]
def highLinCoeff {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k) (l : Fin m) (j : Fin n) : ℤ :=
  evalA (sys l) j (k j) - (k j : ℤ)

/-- Definitional expansion of `highLinCoeff`. -/
theorem highLinCoeff_def {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    (l : Fin m) (j : Fin n) :
    highLinCoeff sys l j = evalA (sys l) j (k j) - (k j : ℤ) := rfl

/-- For `k j ≤ q`, `highLinCoeff sys l j + q = evalA (sys l) j q`. -/
@[simp, grind =]
theorem highLinCoeff_add_eq_evalA {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    (l : Fin m) (j : Fin n) {q : ℕ} (hq : k j ≤ q) :
    highLinCoeff sys l j + (q : ℤ) = evalA (sys l) j q := by
  rw [highLinCoeff_def, evalA_eq_add_sub_of_ge (sys l) j hq]; omega

/-- Constant term $b_l = \mathrm{trop}_{P_l}(L) \in \mathrm{WithTop}\, \mathbb{Z}$ induced by a
fixed low part `L` in equation `l`. -/
@[expose]
noncomputable def highLinConst {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    (L : Fin n → Set ℕ) (l : Fin m) : WithTop ℤ :=
  tropEval (sys l) L

/-- Definitional expansion of `highLinConst`. -/
theorem highLinConst_def {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    (L : Fin n → Set ℕ) (l : Fin m) :
    highLinConst sys L l = tropEval (sys l) L := rfl

/-- On the empty low part `⊥`, `highLinConst sys ⊥ l = ⊤`. -/
@[simp, grind =]
theorem highLinConst_bot {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k) (l : Fin m) :
    highLinConst sys ⊥ l = ⊤ :=
  tropEval_bot (sys l)

/-- `highLinConst sys L l ≠ ⊤ ↔ L ≠ ⊥`. -/
theorem highLinConst_ne_top_iff {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    {L : Fin n → Set ℕ} (l : Fin m) :
    highLinConst sys L l ≠ ⊤ ↔ L ≠ ⊥ :=
  tropEval_ne_top_iff (sys l)

/-- When every entry of `L j` lies below `k j`, `highLinConst sys L l` equals the minimum of
`evalA (sys l) j α` over all `j` and `α ∈ L j` (or `⊤` if `L = ⊥`). -/
theorem highLinConst_eq_inf_evalA {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    {L : Fin n → Set ℕ} (hL : ∀ j, ∀ x ∈ L j, x < k j) (l : Fin m) :
    highLinConst sys L l =
      Finset.univ.inf fun p : (Σ j : Fin n, Fin (k j)) ↦
        let _ := Classical.dec (p.2.1 ∈ L p.1)
        if p.2.1 ∈ L p.1 then ((evalA (sys l) p.1 p.2.1 : ℤ) : WithTop ℤ) else ⊤ := by
  classical
  rw [highLinConst_def, tropEval_eq_inf_tropEval1]
  apply le_antisymm
  · refine Finset.le_inf fun ⟨j, α⟩ _ ↦ ?_
    split_ifs with hmem
    · exact le_trans (Finset.inf_le (Finset.mem_univ j))
        ((tropEval1_isGLB_evalA1 (sys l j) (L j)).1 ⟨α.1, hmem, rfl⟩)
    · exact le_top
  · refine Finset.le_inf fun j _ ↦ (tropEval1_isGLB_evalA1 (sys l j) (L j)).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle := Finset.inf_le (f := fun p : (Σ j : Fin n, Fin (k j)) ↦
      if p.2.1 ∈ L p.1 then ((evalA (sys l) p.1 p.2.1 : ℤ) : WithTop ℤ) else ⊤)
      (Finset.mem_univ ⟨j, ⟨x, hL j x hx⟩⟩)
    simpa [hx] using hle

/-- Combine a low part `L` with a high-variable assignment `q` supported on `J`. -/
@[expose]
def highCombine {n : ℕ} (L : Fin n → Set ℕ) (J : Finset (Fin n)) (q : Fin n → ℕ) :
    Fin n → Set ℕ :=
  fun j ↦ L j ∪ if j ∈ J then {q j} else ∅

/-- Coordinate evaluation of `highCombine`. -/
@[simp, grind =]
theorem highCombine_apply {n : ℕ} (L : Fin n → Set ℕ) (J : Finset (Fin n)) (q : Fin n → ℕ)
    (j : Fin n) :
    highCombine L J q j = L j ∪ if j ∈ J then {q j} else ∅ := rfl

/-- The tropical linear form induced by equation `l` on the high variables `q` over `J` with
constant term `highLinConst sys L l`. -/
@[expose]
noncomputable def highLinTerm {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    (L : Fin n → Set ℕ) (J : Finset (Fin n)) (q : Fin n → ℕ) (l : Fin m) :
    Option (Fin n) → WithTop ℤ
  | none => highLinConst sys L l
  | some j => if j ∈ J then ((highLinCoeff sys l j + (q j : ℤ) : ℤ) : WithTop ℤ) else ⊤

/-- `highLinTerm` at `none` is `highLinConst sys L l`. -/
@[simp, grind =]
theorem highLinTerm_none {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    (L : Fin n → Set ℕ) (J : Finset (Fin n)) (q : Fin n → ℕ) (l : Fin m) :
    highLinTerm sys L J q l none = highLinConst sys L l := rfl

/-- `highLinTerm` at `some j` is `highLinCoeff sys l j + q j` if `j ∈ J` and `⊤` otherwise. -/
@[simp, grind =]
theorem highLinTerm_some {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    (L : Fin n → Set ℕ) (J : Finset (Fin n)) (q : Fin n → ℕ) (l : Fin m) (j : Fin n) :
    highLinTerm sys L J q l (some j) =
      if j ∈ J then ((highLinCoeff sys l j + (q j : ℤ) : ℤ) : WithTop ℤ) else ⊤ := rfl

/-- Tropical evaluation of `sys l` on `highCombine L J q` coincides with the infimum of
`highLinTerm sys L J q l`. -/
theorem tropEval_highCombine_eq_inf_highLinTerm {m n : ℕ} {k : Fin n → ℕ}
    (sys : TLDESystem m k) (L : Fin n → Set ℕ) (J : Finset (Fin n)) {q : Fin n → ℕ}
    (hq : ∀ j ∈ J, k j ≤ q j) (l : Fin m) :
    tropEval (sys l) (highCombine L J q) = Finset.univ.inf (highLinTerm sys L J q l) := by
  let H : Fin n → Set ℕ := fun j ↦ if j ∈ J then {q j} else ∅
  rw [show highCombine L J q = L ⊔ H from rfl, tropEval_sup]
  have hH : tropEval (sys l) H =
      Finset.univ.inf (fun j : Fin n ↦ highLinTerm sys L J q l (some j)) := by
    rw [tropEval_eq_inf_tropEval1]
    refine Finset.inf_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ J
    · simp only [H, hj, ite_true, highLinTerm_some, ← coe_evalA1_eq_tropEval1_singleton,
        highLinCoeff_add_eq_evalA sys l j (hq j hj), evalA_eq_evalA1]
    · simp [H, hj]
  rw [hH]
  apply le_antisymm
  · refine Finset.le_inf fun o _ ↦ ?_
    cases o with
    | none => exact min_le_left _ _
    | some j => exact le_trans (min_le_right _ _) (Finset.inf_le (Finset.mem_univ j))
  · exact le_min (Finset.inf_le (Finset.mem_univ (none : Option (Fin n))))
      (Finset.le_inf fun j _ ↦ Finset.inf_le (Finset.mem_univ (some j)))

/-- Tropical vanishing of the induced high-variable linear equation implies `IsSol (sys l)`. -/
theorem isSol_highCombine_of_tropVanishes {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    {L : Fin n → Set ℕ} (hL : ∀ j, ∀ x ∈ L j, x < k j)
    (J : Finset (Fin n)) {q : Fin n → ℕ} (hq : ∀ j ∈ J, k j ≤ q j) (l : Fin m)
    (hv : TropVanishes Finset.univ (highLinTerm sys L J q l)) :
    IsSol (sys l) (highCombine L J q) := by
  let H : Fin n → Set ℕ := fun j ↦ if j ∈ J then {q j} else ∅
  have heval := tropEval_highCombine_eq_inf_highLinTerm sys L J hq l
  rw [isSol_iff, heval]
  rcases hv with htop | ⟨o₁, _, o₂, _, h12, h1, h2⟩
  · exact Or.inl htop
  · by_cases htop : Finset.univ.inf (highLinTerm sys L J q l) = ⊤
    · exact Or.inl htop
    · have hattain_some : ∀ j : Fin n,
          highLinTerm sys L J q l (some j) = Finset.univ.inf (highLinTerm sys L J q l) →
          ∃ i : Fin (k j + 1),
            tldeTerm (sys l) (highCombine L J q) ⟨j, i⟩ =
              Finset.univ.inf (highLinTerm sys L J q l) ∧ j ∈ J ∧
            ((sys l j i + (q j : ℤ) - (i.1 : ℤ) : ℤ) : WithTop ℤ) =
              Finset.univ.inf (highLinTerm sys L J q l) := fun j hj_eq ↦ by
        have hjJ : j ∈ J := by
          by_contra hnot; simp only [highLinTerm_some, hnot, ite_false] at hj_eq
          exact htop hj_eq.symm
        obtain ⟨i, hiq, hAi⟩ := exists_evalA1_eq (sys l j) (q j)
        have hval : ((sys l j i + (q j : ℤ) - (i.1 : ℤ) : ℤ) : WithTop ℤ) =
            Finset.univ.inf (highLinTerm sys L J q l) := by
          rw [← hj_eq, highLinTerm_some, ite_eq_left_iff.mpr (fun h ↦ (h hjJ).elim),
            highLinCoeff_add_eq_evalA sys l j (hq j hjJ), evalA_eq_evalA1, hAi]
        refine ⟨i, le_antisymm ?_ (heval ▸ Finset.inf_le (Finset.mem_univ (⟨j, i⟩ : TermIdx k))),
          hjJ, hval⟩
        rw [← hval, tldeTerm_def, highCombine_apply, ite_eq_left_iff.mpr (fun h ↦ (h hjJ).elim),
          tropVal_union]
        calc (sys l j i : WithTop ℤ) + min (tropVal (L j) i.1) (tropVal {q j} i.1)
            ≤ (sys l j i : WithTop ℤ) + tropVal {q j} i.1 := add_le_add_right (min_le_right _ _) _
          _ = _ := by rw [tropVal_singleton_of_le hiq, ← WithTop.coe_add]; congr 1; omega
      have hnone_some : ∀ j : Fin n,
          highLinTerm sys L J q l none = Finset.univ.inf (highLinTerm sys L J q l) →
          highLinTerm sys L J q l (some j) = Finset.univ.inf (highLinTerm sys L J q l) →
          ∃ i₁ i₂ : TermIdx k, i₁ ≠ i₂ ∧
            tldeTerm (sys l) (highCombine L J q) i₁ = Finset.univ.inf (highLinTerm sys L J q l) ∧
            tldeTerm (sys l) (highCombine L J q) i₂ = Finset.univ.inf (highLinTerm sys L J q l) :=
        fun j hnone hsome ↦ by
          obtain ⟨i₂, hi₂, hjJ, hq_eq⟩ := hattain_some j hsome
          have hne_univ : (Finset.univ : Finset (TermIdx k)).Nonempty :=
            ⟨⟨j, i₂⟩, Finset.mem_univ _⟩
          obtain ⟨idx₁, _, hidx₁⟩ := Finset.exists_mem_eq_inf _ hne_univ (tldeTerm (sys l) L)
          have hidx₁_eq : tldeTerm (sys l) L idx₁ = Finset.univ.inf (highLinTerm sys L J q l) :=
            hidx₁.symm.trans hnone
          have hv_ne : tropVal (L idx₁.1) idx₁.2.1 ≠ ⊤ := fun hvtop ↦
            htop (hidx₁_eq.symm.trans (by simp [tldeTerm_def, hvtop]))
          obtain ⟨x, hxL, _, hveq, _⟩ := exists_mem_tropVal_eq hv_ne
          have hidx₁_comb : tldeTerm (sys l) (highCombine L J q) idx₁ =
              Finset.univ.inf (highLinTerm sys L J q l) :=
            le_antisymm (by
              rw [← hidx₁_eq, show highCombine L J q = L ⊔ H from rfl, tldeTerm_sup]
              exact min_le_left _ _) (heval ▸ Finset.inf_le (Finset.mem_univ idx₁))
          refine ⟨idx₁, ⟨j, i₂⟩, fun heq ↦ ?_, hidx₁_comb, hi₂⟩
          subst heq
          dsimp only at hidx₁_eq hveq hxL
          have hx_eq : ((sys l j i₂ + (x : ℤ) - (i₂.1 : ℤ) : ℤ) : WithTop ℤ) =
              ((sys l j i₂ + (q j : ℤ) - (i₂.1 : ℤ) : ℤ) : WithTop ℤ) := by
            rw [hq_eq, ← hidx₁_eq, tldeTerm_def, hveq, ← WithTop.coe_add]
            congr 1; dsimp only; omega
          have := WithTop.coe_eq_coe.mp hx_eq
          have := hL j x hxL; have := hq j hjJ; omega
      cases o₁ with
      | none =>
        cases o₂ with
        | none => exact (h12 rfl).elim
        | some j₂ => exact Or.inr (hnone_some j₂ h1 h2)
      | some j₁ =>
        cases o₂ with
        | none => exact Or.inr (hnone_some j₁ h2 h1)
        | some j₂ =>
          have hj12 : j₁ ≠ j₂ := fun h ↦ h12 (by rw [h])
          obtain ⟨i₁, hi₁, _, _⟩ := hattain_some j₁ h1
          obtain ⟨i₂, hi₂, _, _⟩ := hattain_some j₂ h2
          exact Or.inr ⟨⟨j₁, i₁⟩, ⟨j₂, i₂⟩, fun h ↦ hj12 (by cases h; rfl), hi₁, hi₂⟩

/-- If neither the low part `L` nor any single high variable `j ∈ J` already solves `sys l`, then
`IsSol (sys l) (highCombine L J q)` implies tropical vanishing of `highLinTerm sys L J q l`. -/
theorem tropVanishes_highLinTerm_of_isSol {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    {L : Fin n → Set ℕ} (J : Finset (Fin n)) {q : Fin n → ℕ}
    (hq : ∀ j ∈ J, k j ≤ q j) (l : Fin m)
    (hL_not : ¬ IsSol (sys l) L)
    (hH_not : ∀ j ∈ J, ¬ IsInHyperplaneA (sys l) j (k j))
    (hsol : IsSol (sys l) (highCombine L J q)) :
    TropVanishes Finset.univ (highLinTerm sys L J q l) := by
  let H : Fin n → Set ℕ := fun j ↦ if j ∈ J then {q j} else ∅
  have heval := tropEval_highCombine_eq_inf_highLinTerm sys L J hq l
  rcases isSol_iff.mp hsol with htop | ⟨idx₁, idx₂, h12, h1, h2⟩
  · exact Or.inl (heval.symm.trans htop)
  · by_cases htop : Finset.univ.inf (highLinTerm sys L J q l) = ⊤
    · exact Or.inl htop
    · rw [heval] at h1 h2
      have hsrc : ∀ idx : TermIdx k,
          tldeTerm (sys l) (highCombine L J q) idx = Finset.univ.inf (highLinTerm sys L J q l) →
          tldeTerm (sys l) L idx = Finset.univ.inf (highLinTerm sys L J q l) ∨
          (idx.1 ∈ J ∧ tldeTerm (sys l) H idx = Finset.univ.inf (highLinTerm sys L J q l)) :=
        fun idx hidx ↦ by
          rw [show highCombine L J q = L ⊔ H from rfl, tldeTerm_sup] at hidx
          rcases min_cases (tldeTerm (sys l) L idx) (tldeTerm (sys l) H idx) with
            ⟨hm, _⟩ | ⟨hm, _⟩
          · exact Or.inl (hm.symm.trans hidx)
          · refine Or.inr ⟨?_, hm.symm.trans hidx⟩
            by_contra hnot
            exact htop ((hm.symm.trans hidx).symm.trans (by simp [tldeTerm_def, H, hnot]))
      have hnone_of_L : ∀ idx : TermIdx k,
          tldeTerm (sys l) L idx = Finset.univ.inf (highLinTerm sys L J q l) →
          highLinTerm sys L J q l none = Finset.univ.inf (highLinTerm sys L J q l) :=
        fun idx hidx ↦ le_antisymm
          (by
            rw [highLinTerm_none, highLinConst_def, ← hidx]
            exact Finset.inf_le (Finset.mem_univ idx))
          (Finset.inf_le (Finset.mem_univ none))
      have hsome_of_H : ∀ idx : TermIdx k, idx.1 ∈ J →
          tldeTerm (sys l) H idx = Finset.univ.inf (highLinTerm sys L J q l) →
          highLinTerm sys L J q l (some idx.1) = Finset.univ.inf (highLinTerm sys L J q l) :=
        fun idx hjJ hidx ↦ le_antisymm (by
          rw [highLinTerm_some, ite_eq_left_iff.mpr (fun h ↦ (h hjJ).elim),
            highLinCoeff_add_eq_evalA sys l idx.1 (hq idx.1 hjJ), evalA_eq_evalA1,
            coe_evalA1_eq_tropEval1_singleton, ← hidx,
            show tldeTerm (sys l) H idx = tlde1Term (sys l idx.1) {q idx.1} idx.2 by
              simp [tldeTerm_def, tlde1Term_def, H, hjJ]]
          exact Finset.inf_le (Finset.mem_univ idx.2))
          (Finset.inf_le (Finset.mem_univ (some idx.1)))
      rcases hsrc idx₁ h1 with hL1 | ⟨hj₁J, hH1⟩ <;>
      rcases hsrc idx₂ h2 with hL2 | ⟨hj₂J, hH2⟩
      · exfalso
        have hLeval : tropEval (sys l) L = Finset.univ.inf (highLinTerm sys L J q l) :=
          hnone_of_L idx₁ hL1
        exact hL_not (isSol_iff.mpr (Or.inr ⟨idx₁, idx₂, h12, hL1.trans hLeval.symm,
          hL2.trans hLeval.symm⟩))
      · exact Or.inr ⟨none, Finset.mem_univ _, some idx₂.1, Finset.mem_univ _,
          (Option.some_ne_none _).symm, hnone_of_L idx₁ hL1, hsome_of_H idx₂ hj₂J hH2⟩
      · exact Or.inr ⟨some idx₁.1, Finset.mem_univ _, none, Finset.mem_univ _,
          Option.some_ne_none _, hsome_of_H idx₁ hj₁J hH1, hnone_of_L idx₂ hL2⟩
      · by_cases hj12 : idx₁.1 = idx₂.1
        · exfalso
          apply hH_not idx₁.1 hj₁J
          rw [isInHyperplaneA_iff, ← isInHyperplaneA1_iff_of_ge (hq idx₁.1 hj₁J),
            isInHyperplaneA1_def, isSol1_iff]
          have hqeval : tropEval1 (sys l idx₁.1) {q idx₁.1} =
              Finset.univ.inf (highLinTerm sys L J q l) := by
            rw [← coe_evalA1_eq_tropEval1_singleton, ← evalA_eq_evalA1,
              ← highLinCoeff_add_eq_evalA sys l idx₁.1 (hq idx₁.1 hj₁J)]
            simpa [highLinTerm_some, hj₁J] using hsome_of_H idx₁ hj₁J hH1
          rcases idx₁ with ⟨j₁, i₁⟩; rcases idx₂ with ⟨j₂, i₂⟩
          dsimp only at hj12 h12 hH1 hH2 hqeval hj₁J hj₂J; subst hj12
          exact Or.inr ⟨i₁, i₂, fun h ↦ h12 (by rw [h]),
            by rw [hqeval]; simpa [tldeTerm_def, tlde1Term_def, H, hj₁J] using hH1,
            by rw [hqeval]; simpa [tldeTerm_def, tlde1Term_def, H, hj₁J] using hH2⟩
        · exact Or.inr ⟨some idx₁.1, Finset.mem_univ _, some idx₂.1, Finset.mem_univ _,
            fun h ↦ hj12 (Option.some.inj h), hsome_of_H idx₁ hj₁J hH1, hsome_of_H idx₂ hj₂J hH2⟩

/-- Equivalence between `IsSol (sys l) (highCombine L J q)` and tropical vanishing of the induced
high-variable linear equation `highLinTerm sys L J q l`. -/
theorem isSol_highCombine_iff_tropVanishes {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    {L : Fin n → Set ℕ} (hL : ∀ j, ∀ x ∈ L j, x < k j)
    (J : Finset (Fin n)) {q : Fin n → ℕ} (hq : ∀ j ∈ J, k j ≤ q j) (l : Fin m)
    (hL_not : ¬ IsSol (sys l) L)
    (hH_not : ∀ j ∈ J, ¬ IsInHyperplaneA (sys l) j (k j)) :
    IsSol (sys l) (highCombine L J q) ↔ TropVanishes Finset.univ (highLinTerm sys L J q l) :=
  ⟨tropVanishes_highLinTerm_of_isSol sys J hq l hL_not hH_not,
    isSol_highCombine_of_tropVanishes sys hL J hq l⟩

/-- For a regular equation `sys l` not solved by `L`, `IsSol (sys l) (highCombine L J q)` is
equivalent to tropical vanishing of `highLinTerm sys L J q l`. -/
theorem isSol_highCombine_iff_tropVanishes_of_isRegular {m n : ℕ} {k : Fin n → ℕ}
    (sys : TLDESystem m k) {L : Fin n → Set ℕ} (hL : ∀ j, ∀ x ∈ L j, x < k j)
    (J : Finset (Fin n)) {q : Fin n → ℕ} (hq : ∀ j ∈ J, k j ≤ q j) (l : Fin m)
    (hreg : IsRegular (sys l)) (hL_not : ¬ IsSol (sys l) L) :
    IsSol (sys l) (highCombine L J q) ↔ TropVanishes Finset.univ (highLinTerm sys L J q l) :=
  isSol_highCombine_iff_tropVanishes sys hL J hq l hL_not fun j _ ↦ by
    rw [isInHyperplaneA_iff]; exact (isRegular_iff.mp hreg).1 j ⟨k j, Nat.lt_succ_self _⟩

/-- Finite-branching pair bound for a non-homogeneous high-variable equation: if a pair `(j₁, j₂)`
attains the minimum with finite constant term `b`, then each `q jᵢ` lies in `[k jᵢ, b - b_{l, jᵢ}]`
and the two linear terms are equal. -/
theorem highLin_pair_bounds {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    {L : Fin n → Set ℕ} {J : Finset (Fin n)} {q : Fin n → ℕ} (hq : ∀ j ∈ J, k j ≤ q j)
    {l : Fin m} {b : ℤ} (hb : highLinConst sys L l = (b : WithTop ℤ))
    {j₁ j₂ : Fin n} (hj₁ : j₁ ∈ J) (hj₂ : j₂ ∈ J)
    (h1 : highLinTerm sys L J q l (some j₁) = Finset.univ.inf (highLinTerm sys L J q l))
    (h2 : highLinTerm sys L J q l (some j₂) = Finset.univ.inf (highLinTerm sys L J q l)) :
    k j₁ ≤ q j₁ ∧ (q j₁ : ℤ) ≤ b - highLinCoeff sys l j₁ ∧
    k j₂ ≤ q j₂ ∧ (q j₂ : ℤ) ≤ b - highLinCoeff sys l j₂ ∧
    highLinCoeff sys l j₁ + (q j₁ : ℤ) = highLinCoeff sys l j₂ + (q j₂ : ℤ) := by
  have hle_b : Finset.univ.inf (highLinTerm sys L J q l) ≤ (b : WithTop ℤ) := by
    rw [← hb, ← highLinTerm_none sys L J q l]; exact Finset.inf_le (Finset.mem_univ none)
  have h1' : highLinCoeff sys l j₁ + (q j₁ : ℤ) ≤ b :=
    WithTop.coe_le_coe.mp (by simpa [highLinTerm_some, hj₁] using h1.le.trans hle_b)
  have h2' : highLinCoeff sys l j₂ + (q j₂ : ℤ) ≤ b :=
    WithTop.coe_le_coe.mp (by simpa [highLinTerm_some, hj₂] using h2.le.trans hle_b)
  have heq12 := h1.trans h2.symm
  simp only [highLinTerm_some, hj₁, hj₂, ite_true, WithTop.coe_eq_coe] at heq12
  exact ⟨hq j₁ hj₁, by omega, hq j₂ hj₂, by omega, heq12⟩

/-- Singleton determination for a non-homogeneous high-variable equation: if `j₀` matches the finite
constant term `b`, then `q j₀ = b - highLinCoeff sys l j₀`. -/
theorem highLin_singleton_eq {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    {L : Fin n → Set ℕ} {J : Finset (Fin n)} {q : Fin n → ℕ}
    {l : Fin m} {b : ℤ} (hb : highLinConst sys L l = (b : WithTop ℤ))
    {j₀ : Fin n} (hj₀ : j₀ ∈ J)
    (hmatch : highLinTerm sys L J q l (some j₀) = highLinTerm sys L J q l none) :
    (q j₀ : ℤ) = b - highLinCoeff sys l j₀ := by
  simp only [highLinTerm_some, hj₀, ite_true, highLinTerm_none, hb, WithTop.coe_eq_coe] at hmatch
  omega

/-- Exhaustive branching dichotomy for a non-homogeneous tropical linear equation with finite
constant term `b`: either two distinct variables attain the minimum within `[k j, b - b_{l, j}]`,
or one variable matches `b` uniquely. -/
theorem highLin_branching_cases {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    {L : Fin n → Set ℕ} {J : Finset (Fin n)} {q : Fin n → ℕ} (hq : ∀ j ∈ J, k j ≤ q j)
    {l : Fin m} {b : ℤ} (hb : highLinConst sys L l = (b : WithTop ℤ))
    (hv : TropVanishes Finset.univ (highLinTerm sys L J q l)) :
    (∃ j₁ ∈ J, ∃ j₂ ∈ J, j₁ ≠ j₂ ∧
      k j₁ ≤ q j₁ ∧ (q j₁ : ℤ) ≤ b - highLinCoeff sys l j₁ ∧
      k j₂ ≤ q j₂ ∧ (q j₂ : ℤ) ≤ b - highLinCoeff sys l j₂ ∧
      highLinCoeff sys l j₁ + (q j₁ : ℤ) = highLinCoeff sys l j₂ + (q j₂ : ℤ)) ∨
    (∃ j₀ ∈ J, (q j₀ : ℤ) = b - highLinCoeff sys l j₀) := by
  have hnot_top : Finset.univ.inf (highLinTerm sys L J q l) ≠ ⊤ := fun htop ↦ by
    have hle : Finset.univ.inf (highLinTerm sys L J q l) ≤ (b : WithTop ℤ) := by
      rw [← hb, ← highLinTerm_none sys L J q l]; exact Finset.inf_le (Finset.mem_univ none)
    exact WithTop.coe_ne_top (top_le_iff.mp (htop ▸ hle))
  have hmemJ : ∀ j, highLinTerm sys L J q l (some j) = Finset.univ.inf (highLinTerm sys L J q l) →
      j ∈ J := fun j hj ↦ by
    by_contra hnot; simp only [highLinTerm_some, hnot, ite_false] at hj; exact hnot_top hj.symm
  rcases hv with htop | ⟨o₁, _, o₂, _, h12, h1, h2⟩
  · exact (hnot_top htop).elim
  · cases o₁ with
    | none =>
      cases o₂ with
      | none => exact (h12 rfl).elim
      | some j₂ => exact Or.inr ⟨j₂, hmemJ j₂ h2, highLin_singleton_eq sys hb (hmemJ j₂ h2)
          (h2.trans h1.symm)⟩
    | some j₁ =>
      cases o₂ with
      | none => exact Or.inr ⟨j₁, hmemJ j₁ h1, highLin_singleton_eq sys hb (hmemJ j₁ h1)
          (h1.trans h2.symm)⟩
      | some j₂ => exact Or.inl ⟨j₁, hmemJ j₁ h1, j₂, hmemJ j₂ h2,
          fun h ↦ h12 (by rw [h]), highLin_pair_bounds sys hq hb (hmemJ j₁ h1) (hmemJ j₂ h2) h1 h2⟩

/-- The candidate set of integer values `q j ∈ [k j, b - highLinCoeff sys l j]` is finite. -/
theorem highLin_candidate_set_finite {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    (l : Fin m) (j : Fin n) (b : ℤ) :
    {x : ℕ | k j ≤ x ∧ (x : ℤ) ≤ b - highLinCoeff sys l j}.Finite :=
  (Set.finite_Iic (b - highLinCoeff sys l j).toNat).subset fun x hx ↦ by
    simp only [Set.mem_Iic]; have := hx.2; omega

/-- Homogeneous shift invariance: if a purely high-variable tuple `highCombine ⊥ J q` solves `sys`,
then shifting every coordinate in `J` by any `d : ℕ` still yields a solution of `sys`. -/
theorem isSysSol_high_shift {m n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem m k}
    {J : Finset (Fin n)} {q : Fin n → ℕ} (hq : ∀ j ∈ J, k j ≤ q j)
    (hsol : IsSysSol sys (highCombine ⊥ J q)) (d : ℕ) :
    IsSysSol sys (highCombine ⊥ J (fun j ↦ q j + d)) := fun l ↦ by
  have hshift_term : ∀ idx : TermIdx k,
      tldeTerm (sys l) (highCombine ⊥ J (fun j ↦ q j + d)) idx =
        tldeTerm (sys l) (highCombine ⊥ J q) idx + ((d : ℤ) : WithTop ℤ) := fun ⟨j, i⟩ ↦ by
    by_cases hj : j ∈ J
    · have hiq : i.1 ≤ q j := le_trans (Nat.lt_succ_iff.mp i.2) (hq j hj)
      have hiqd : i.1 ≤ q j + d := le_trans hiq (Nat.le_add_right _ _)
      simp only [tldeTerm_def, highCombine_apply, Pi.bot_apply, Set.bot_eq_empty,
        Set.empty_union, hj, ite_true, tropVal_singleton_of_le hiq, tropVal_singleton_of_le hiqd,
        ← WithTop.coe_add]
      congr 1; omega
    · simp [tldeTerm_def, highCombine_apply, hj]
  have hshift_eval :
      tropEval (sys l) (highCombine ⊥ J (fun j ↦ q j + d)) =
        tropEval (sys l) (highCombine ⊥ J q) + ((d : ℤ) : WithTop ℤ) := by
    rw [tropEval_def, tropEval_def]
    apply le_antisymm
    · by_cases htop : Finset.univ.inf (tldeTerm (sys l) (highCombine ⊥ J q)) = ⊤
      · rw [htop, WithTop.top_add]; exact le_top
      · obtain ⟨idx, _, hidx⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset (TermIdx k))
          (by by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
              exact htop (by rw [hempty]; rfl))
          (tldeTerm (sys l) (highCombine ⊥ J q))
        calc _ ≤ tldeTerm (sys l) (highCombine ⊥ J (fun j ↦ q j + d)) idx :=
                Finset.inf_le (Finset.mem_univ idx)
          _ = Finset.univ.inf (tldeTerm (sys l) (highCombine ⊥ J q)) + ((d : ℤ) : WithTop ℤ) := by
                rw [hshift_term idx, hidx]
    · exact Finset.le_inf fun idx _ ↦ by
        rw [hshift_term idx]; exact add_le_add_left (Finset.inf_le (Finset.mem_univ idx)) _
  rcases isSol_iff.mp (hsol l) with htop | ⟨i₁, i₂, h12, h1, h2⟩
  · exact isSol_iff.mpr (Or.inl (by rw [hshift_eval, htop, WithTop.top_add]))
  · exact isSol_iff.mpr (Or.inr ⟨i₁, i₂, h12,
      by rw [hshift_term, hshift_eval, h1], by rw [hshift_term, hshift_eval, h2]⟩)

/-- A nonzero purely high-variable solution produces infinitely many distinct solutions by
uniform shifting. -/
theorem infinite_sysSol_of_high_sysSol {m n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem m k}
    {J : Finset (Fin n)} (hJ : J.Nonempty) {q : Fin n → ℕ} (hq : ∀ j ∈ J, k j ≤ q j)
    (hsol : IsSysSol sys (highCombine ⊥ J q)) :
    (Set.range (fun d : ℕ ↦ highCombine ⊥ J (fun j ↦ q j + d))).Infinite ∧
    (sysSolSet sys).Infinite := by
  have hinj : Function.Injective (fun d : ℕ ↦ highCombine ⊥ J (fun j ↦ q j + d)) :=
    fun d₁ d₂ heq ↦ by
      obtain ⟨j₀, hj₀⟩ := hJ
      have hcoord := congr_fun heq j₀
      simp only [highCombine_apply, Pi.bot_apply, Set.bot_eq_empty, Set.empty_union,
        hj₀, ite_true, Set.singleton_eq_singleton_iff] at hcoord
      omega
  have hinf := Set.infinite_range_of_injective hinj
  exact ⟨hinf, hinf.mono fun S hS ↦ by rcases hS with ⟨d, rfl⟩; exact isSysSol_high_shift hq hsol d⟩

/-- A system admitting a nonzero purely high-variable solution is non-holonomic. -/
theorem not_isHolonomic_of_high_sysSol {m n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem m k}
    {J : Finset (Fin n)} (hJ : J.Nonempty) {q : Fin n → ℕ} (hq : ∀ j ∈ J, k j ≤ q j)
    (hsol : IsSysSol sys (highCombine ⊥ J q)) :
    ¬ IsHolonomic sys := by
  apply not_isHolonomic_of_arbitrarily_large_finite_sol
  intro B
  refine ⟨highCombine ⊥ J (fun j ↦ q j + B), isSysSol_high_shift hq hsol B, ?_,
    fun j ↦ by by_cases hj : j ∈ J <;> simp [highCombine_apply, hj], fun j x hx ↦ ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hJ
    intro hbot; have := congr_fun hbot j₀; simp [highCombine_apply, hj₀] at this
  · by_cases hj : j ∈ J
    · simp only [highCombine_apply, Pi.bot_apply, Set.bot_eq_empty, Set.empty_union,
        hj, ite_true, Set.mem_singleton_iff] at hx
      omega
    · simp [highCombine_apply, hj] at hx

end HighVariableReduction

end Papers.arxiv_2503_23703
