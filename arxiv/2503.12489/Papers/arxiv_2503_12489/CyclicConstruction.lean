module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "A new perspective on Willems' fundamental lemma: Universality of persistently
   exciting inputs", arXiv:2503.12489 (v2), https://arxiv.org/abs/2503.12489v2, DOI:
   https://doi.org/10.1109/LCSYS.2025.3576276. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12489.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Cyclic Jordan-Block Construction and Spectral Invertibility

This module formalizes the constructive algebraic and spectral lemmas used in the proofs of
Lemma `\label{lem:henk}` and Proposition `\label{prop:m1}` of Shakouri, van Waarde, and
Camlibel (`arXiv:2503.12489v2`):

1. **Jordan-shift cyclic pair**: the `n × n` upper-bidiagonal Jordan block `jordanShiftMatrix n λ`
   with diagonal `λ` and superdiagonal `1`, paired with the final standard basis vector
   `lastCoordVec n = e_{n-1}`, is controllable (`isControllable_jordanShiftMatrix`).
2. **Avoidance of the polynomial-vector root locus `Λ(η)`**: for any nonzero block vector
   `η : Fin k → Fin m → ℝ`, `polyRootSet η` is finite (`finite_polyRootSet`) and there exists a
   real scalar `λ₀ ∉ polyRootSet η` (`exists_real_not_mem_polyRootSet`).
3. **Controllability of `(J(λ₀), B)`**: when `λ₀ ∉ polyRootSet η`, the input matrix
   `B = ∑_{i=0}^{k-1} J(λ₀)^i ζ η_iᵀ` forms a controllable pair with `J(λ₀)`
   (`isControllable_jordanShiftMatrix_of_not_mem_polyRootSet`).
4. **Orthogonal left vector `ξ`**: the first standard basis vector `firstCoordVec n = e_0` is
   nonzero (`firstCoordVec_ne_zero`) and satisfies `ξᵀ J(λ₀)^i ζ = 0` for all `i < n - 1`
   (`firstCoordVec_dotProduct_pow_mulVec_eq_zero`).
5. **Single-input spectral invertibility**: for `m = 1`, if `spec A ∩ Λ(η) = ∅`, then the matrix
   polynomial `∑_{i=0}^{k-1} η_i A^i` is invertible
   (`isUnit_aeval_of_disjoint_complexSpectrum`).

## Main declarations

- `Papers.arxiv_2503_12489.jordanShiftMatrix`, `Papers.arxiv_2503_12489.lastCoordVec`,
  `Papers.arxiv_2503_12489.firstCoordVec`,
  `Papers.arxiv_2503_12489.isControllable_jordanShiftMatrix`.
- `Papers.arxiv_2503_12489.finite_polyRootSet`,
  `Papers.arxiv_2503_12489.exists_real_not_mem_polyRootSet`.
- `Papers.arxiv_2503_12489.isControllable_jordanShiftMatrix_of_not_mem_polyRootSet`.
- `Papers.arxiv_2503_12489.firstCoordVec_ne_zero`,
  `Papers.arxiv_2503_12489.firstCoordVec_dotProduct_pow_mulVec_eq_zero`.
- `Papers.arxiv_2503_12489.isUnit_aeval_of_disjoint_complexSpectrum`.

## Source correspondence

- `root.tex`, Section III (`\label{sec:III}`, proof of
  `\label{lem:henk}`): `jordanShiftMatrix`, `lastCoordVec`, `isControllable_jordanShiftMatrix`,
  `finite_polyRootSet`, `exists_real_not_mem_polyRootSet`,
  `isControllable_jordanShiftMatrix_of_not_mem_polyRootSet`, `firstCoordVec_ne_zero`,
  `firstCoordVec_dotProduct_pow_mulVec_eq_zero`.
- `root.tex`, Section IV-B:
  `isUnit_aeval_of_disjoint_complexSpectrum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_12489

open Matrix Polynomial PaperLib.Matrix

/-! ### Jordan-shift cyclic pair and Krylov orbit -/

section JordanShift

/-- Upper-bidiagonal Jordan matrix `J(c)` of size `n × n` with diagonal entries `c` and
superdiagonal entries `1`. -/
def jordanShiftMatrix (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if i = j then c else 0) + (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)

/-- Entrywise evaluation of `jordanShiftMatrix`. -/
@[simp]
theorem jordanShiftMatrix_apply (n : ℕ) (c : ℝ) (i j : Fin n) :
    jordanShiftMatrix n c i j =
      (if i = j then c else 0) + (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) := rfl

/-- Nilpotent upper-shift matrix `N_n = jordanShiftMatrix n 0`. -/
def upperShiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- Entrywise evaluation of `upperShiftMatrix`. -/
@[simp]
theorem upperShiftMatrix_apply (n : ℕ) (i j : Fin n) :
    upperShiftMatrix n i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := rfl

/-- Decomposition `jordanShiftMatrix n c = c • 1 + upperShiftMatrix n`. -/
theorem jordanShiftMatrix_eq_smul_one_add (n : ℕ) (c : ℝ) :
    jordanShiftMatrix n c = c • (1 : Matrix (Fin n) (Fin n) ℝ) + upperShiftMatrix n := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Final standard basis vector `e_{n-1} : Fin n → ℝ` (for `1 ≤ n`). -/
def lastCoordVec (n : ℕ) (hn : 1 ≤ n) : Fin n → ℝ :=
  Pi.single ⟨n - 1, by omega⟩ 1

/-- Definitional unfolding of `lastCoordVec`. -/
theorem lastCoordVec_def (n : ℕ) (hn : 1 ≤ n) :
    lastCoordVec n hn = Pi.single ⟨n - 1, by omega⟩ 1 := rfl

/-- First standard basis vector `e_0 : Fin n → ℝ` (for `1 ≤ n`). -/
def firstCoordVec (n : ℕ) (hn : 1 ≤ n) : Fin n → ℝ :=
  Pi.single ⟨0, by omega⟩ 1

/-- `firstCoordVec n hn` is nonzero. -/
theorem firstCoordVec_ne_zero (n : ℕ) (hn : 1 ≤ n) : firstCoordVec n hn ≠ 0 := by
  intro h0
  have h := congrFun h0 ⟨0, by omega⟩
  simp [firstCoordVec] at h

/-- Action of `upperShiftMatrix n` on a standard basis vector `Pi.single ⟨r + 1, _⟩ 1` gives
`Pi.single ⟨r, _⟩ 1`. -/
theorem upperShiftMatrix_mulVec_single_succ {n r : ℕ} (hr : r + 1 < n) :
    upperShiftMatrix n *ᵥ Pi.single (⟨r + 1, hr⟩ : Fin n) (1 : ℝ) =
      Pi.single (⟨r, by omega⟩ : Fin n) (1 : ℝ) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨r + 1, hr⟩]
  · simp only [upperShiftMatrix_apply, Pi.single_eq_same, mul_one]
    by_cases hri : i = ⟨r, by omega⟩
    · subst hri
      simp
    · rw [Pi.single_eq_of_ne hri, ite_eq_right_iff]
      intro hv
      exact absurd (Fin.ext (Nat.succ.inj hv).symm) hri
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Action of `upperShiftMatrix n` on `Pi.single ⟨0, _⟩ 1` is `0`. -/
theorem upperShiftMatrix_mulVec_single_zero {n : ℕ} (hn : 1 ≤ n) :
    upperShiftMatrix n *ᵥ Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [upperShiftMatrix_apply]
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Iterated action of `upperShiftMatrix n` on `lastCoordVec n hn`: for `r < n`,
`(upperShiftMatrix n) ^ r *ᵥ lastCoordVec n hn = Pi.single ⟨n - 1 - r, _⟩ 1`. -/
theorem upperShiftMatrix_pow_mulVec_lastCoordVec {n r : ℕ} (hn : 1 ≤ n) (hr : r < n) :
    (upperShiftMatrix n ^ r) *ᵥ lastCoordVec n hn =
      Pi.single (⟨n - 1 - r, by omega⟩ : Fin n) (1 : ℝ) := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mulVec, lastCoordVec, Nat.sub_zero]
  | succ r ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (by omega)]
    have hidx : (⟨n - 1 - r, by omega⟩ : Fin n) = ⟨(n - 1 - (r + 1)) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, upperShiftMatrix_mulVec_single_succ]

/-- For `r ≥ n`, `(upperShiftMatrix n) ^ r *ᵥ lastCoordVec n hn = 0`. -/
theorem upperShiftMatrix_pow_mulVec_lastCoordVec_of_ge {n r : ℕ} (hn : 1 ≤ n) (hr : n ≤ r) :
    (upperShiftMatrix n ^ r) *ᵥ lastCoordVec n hn = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero =>
    rw [Nat.add_zero]
    have hpow : upperShiftMatrix n ^ n = upperShiftMatrix n ^ ((n - 1) + 1) := by
      congr 1
      omega
    rw [hpow, pow_succ', ← mulVec_mulVec,
      upperShiftMatrix_pow_mulVec_lastCoordVec hn (by omega)]
    have hz : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hz, upperShiftMatrix_mulVec_single_zero hn]
  | succ d ih =>
    rw [Nat.add_succ, pow_succ', ← mulVec_mulVec, ih (Nat.le_add_right n d), mulVec_zero]

/-- Nilpotency: `(upperShiftMatrix n) ^ n = 0` for `1 ≤ n`. -/
theorem upperShiftMatrix_pow_card_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    upperShiftMatrix n ^ n = 0 := by
  ext i j
  have hj : (j : ℕ) < n := j.isLt
  have hcol : Pi.single j (1 : ℝ) =
      (upperShiftMatrix n ^ (n - 1 - (j : ℕ))) *ᵥ lastCoordVec n hn := by
    rw [upperShiftMatrix_pow_mulVec_lastCoordVec hn (by omega)]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have hmul : (upperShiftMatrix n ^ n) *ᵥ Pi.single j (1 : ℝ) = 0 := by
    rw [hcol, mulVec_mulVec, ← pow_add]
    exact upperShiftMatrix_pow_mulVec_lastCoordVec_of_ge hn (by omega)
  have hi := congrFun hmul i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi

/-- Every standard basis vector `Pi.single j 1` lies in `reachableSubmoduleUpTo` of
`(jordanShiftMatrix n c, Matrix.replicateCol (Fin 1) (lastCoordVec n hn))`. -/
theorem single_mem_reachableSubmoduleUpTo_jordanShiftMatrix {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (j : Fin n) :
    Pi.single j (1 : ℝ) ∈
      reachableSubmoduleUpTo (jordanShiftMatrix n c)
        (Matrix.replicateCol (Fin 1) (lastCoordVec n hn)) n := by
  let B := Matrix.replicateCol (Fin 1) (lastCoordVec n hn)
  have hpow_span : ∀ r : ℕ, r < n →
      (upperShiftMatrix n ^ r) *ᵥ lastCoordVec n hn ∈
        reachableSubmoduleUpTo (jordanShiftMatrix n c) B n := by
    intro r hr
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      have hcomm : Commute (upperShiftMatrix n) (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
        simp [Commute, SemiconjBy]
      have hbin : jordanShiftMatrix n c ^ r =
          ∑ k ∈ Finset.range (r + 1),
            (c ^ (r - k) * (Nat.choose r k : ℝ)) • (upperShiftMatrix n ^ k) := by
        rw [jordanShiftMatrix_eq_smul_one_add, add_comm, hcomm.add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ext row col
        simp [smul_pow, Matrix.mul_apply, Matrix.natCast_apply]
        ring
      have hmemJ : (jordanShiftMatrix n c ^ r) *ᵥ lastCoordVec n hn ∈
          reachableSubmoduleUpTo (jordanShiftMatrix n c) B n := by
        have hcol : (jordanShiftMatrix n c ^ r * B) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) =
            (jordanShiftMatrix n c ^ r) *ᵥ lastCoordVec n hn := by
          ext row
          simp [B, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.replicateCol_apply]
        rw [← hcol]
        exact pow_mul_mulVec_mem_reachableSubmoduleUpTo hr _
      rw [hbin, sum_mulVec, Finset.sum_range_succ] at hmemJ
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, one_smul] at hmemJ
      have hinit :
          (∑ k ∈ Finset.range r,
              ((c ^ (r - k) * (Nat.choose r k : ℝ)) • (upperShiftMatrix n ^ k)) *ᵥ
                lastCoordVec n hn) ∈
            reachableSubmoduleUpTo (jordanShiftMatrix n c) B n := by
        refine Submodule.sum_mem _ fun k hk ↦ ?_
        have hkr : k < r := Finset.mem_range.mp hk
        rw [smul_mulVec]
        exact Submodule.smul_mem _ _ (ih k hkr (by omega))
      exact (Submodule.add_mem_iff_right _ hinit).mp hmemJ
  have hj : (j : ℕ) < n := j.isLt
  have heq : Pi.single j (1 : ℝ) =
      (upperShiftMatrix n ^ (n - 1 - (j : ℕ))) *ᵥ lastCoordVec n hn := by
    rw [upperShiftMatrix_pow_mulVec_lastCoordVec hn (by omega)]
    congr 1
    exact Fin.ext (by dsimp; omega)
  rw [heq]
  exact hpow_span (n - 1 - (j : ℕ)) (by omega)

/-- The Jordan-shift pair `(jordanShiftMatrix n c, replicateCol (Fin 1) (lastCoordVec n hn))` is
controllable for every `1 ≤ n` and `c : ℝ`. -/
theorem isControllable_jordanShiftMatrix {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    IsControllable (jordanShiftMatrix n c)
      (Matrix.replicateCol (Fin 1) (lastCoordVec n hn)) := by
  rw [isControllable_iff, Submodule.eq_top_iff']
  intro x
  rw [show x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) by ext i; simp [Pi.single_apply]]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (x j) ?_
  exact reachableSubmoduleUpTo_le_reachableSubmodule _ _ n
    (single_mem_reachableSubmoduleUpTo_jordanShiftMatrix hn c j)

/-- Orthogonality of `firstCoordVec n hn = e_0` to `J(c)^i ζ` for all `i < n - 1`:
`firstCoordVec n hn ⬝ᵥ ((jordanShiftMatrix n c ^ i) *ᵥ lastCoordVec n hn) = 0`. -/
theorem firstCoordVec_dotProduct_pow_mulVec_eq_zero {n i : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (hi : i + 1 < n) :
    firstCoordVec n hn ⬝ᵥ ((jordanShiftMatrix n c ^ i) *ᵥ lastCoordVec n hn) = 0 := by
  have hcomm : Commute (upperShiftMatrix n) (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    simp [Commute, SemiconjBy]
  have hbin : jordanShiftMatrix n c ^ i =
      ∑ k ∈ Finset.range (i + 1),
        (c ^ (i - k) * (Nat.choose i k : ℝ)) • (upperShiftMatrix n ^ k) := by
    rw [jordanShiftMatrix_eq_smul_one_add, add_comm, hcomm.add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext row col
    simp [smul_pow, Matrix.mul_apply, Matrix.natCast_apply]
    ring
  rw [hbin, sum_mulVec, dotProduct_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [smul_mulVec, dotProduct_smul, upperShiftMatrix_pow_mulVec_lastCoordVec hn (by omega)]
  simp only [firstCoordVec, smul_eq_mul, mul_eq_zero]
  right
  rw [dotProduct_single, Pi.single_eq_of_ne]
  · simp
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega

end JordanShift

/-! ### Finiteness of `polyRootSet` and controllability of `(J(λ₀), B)` -/

section RootSetAndControllability

/-- Coordinate polynomial `∑_{i=0}^{k-1} η_i a * X^i` in `ℝ[X]` associated with index
`a : Fin m`. -/
noncomputable def coordPoly {k m : ℕ} (η : Fin k → Fin m → ℝ) (a : Fin m) : ℝ[X] :=
  ∑ i : Fin k, Polynomial.C (η i a) * Polynomial.X ^ (i : ℕ)

/-- Definitional unfolding of `coordPoly`. -/
theorem coordPoly_def {k m : ℕ} (η : Fin k → Fin m → ℝ) (a : Fin m) :
    coordPoly η a = ∑ i : Fin k, Polynomial.C (η i a) * Polynomial.X ^ (i : ℕ) := rfl

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (d : ℕ) : (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

/-- Distributivity of `Polynomial.eval₂` over finite sums of polynomials. -/
theorem eval₂_finset_sum_poly {ι R S : Type*} [Semiring R] [Semiring S] (g : R →+* S)
    (x : S) (s : Finset ι) (f : ι → R[X]) :
    (∑ i ∈ s, f i).eval₂ g x = ∑ i ∈ s, (f i).eval₂ g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- If `η ≠ 0`, there exists `a : Fin m` such that `coordPoly η a ≠ 0`. -/
theorem exists_coordPoly_ne_zero {k m : ℕ} {η : Fin k → Fin m → ℝ} (hη : η ≠ 0) :
    ∃ a : Fin m, coordPoly η a ≠ 0 := by
  have hex : ∃ i a, η i a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hη
    ext i a
    exact hall i a
  obtain ⟨i₀, a₀, hne⟩ := hex
  refine ⟨a₀, fun h0 ↦ hne ?_⟩
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (i₀ : ℕ)) h0
  rw [Polynomial.coeff_zero, coordPoly, coeff_finset_sum] at hc
  simp only [coeff_C_mul, coeff_X_pow] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · simpa using hc
  · intro i _ hne_i
    have hval : (i₀ : ℕ) ≠ (i : ℕ) := fun hv ↦ hne_i (Fin.ext hv.symm)
    simp [hval]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

/-- For any nonzero block vector `η : Fin k → Fin m → ℝ`, `polyRootSet η` is finite. -/
theorem finite_polyRootSet {k m : ℕ} {η : Fin k → Fin m → ℝ} (hη : η ≠ 0) :
    (polyRootSet η).Finite := by
  obtain ⟨a₀, ha₀⟩ := exists_coordPoly_ne_zero hη
  let pℂ : ℂ[X] := (coordPoly η a₀).map (algebraMap ℝ ℂ)
  have hpℂ : pℂ ≠ 0 := Polynomial.map_ne_zero ha₀
  refine (pℂ.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpℂ, Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]
  have hz_sum := congrFun (mem_polyRootSet_iff.mp hz) a₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz_sum
  rw [coordPoly, Polynomial.aeval_def, eval₂_finset_sum_poly]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  simpa [mul_comm] using hz_sum

/-- For any nonzero block vector `η : Fin k → Fin m → ℝ`, there exists `λ₀ : ℝ` such that
`(λ₀ : ℂ) ∉ polyRootSet η`. -/
theorem exists_real_not_mem_polyRootSet {k m : ℕ} {η : Fin k → Fin m → ℝ} (hη : η ≠ 0) :
    ∃ c : ℝ, (c : ℂ) ∉ polyRootSet η := by
  have hfin : ((Complex.ofReal ⁻¹' polyRootSet η) : Set ℝ).Finite :=
    (finite_polyRootSet hη).preimage Complex.ofReal_injective.injOn
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  exact ⟨c, hc⟩

/-- If `(c : ℂ) ∉ polyRootSet η`, then `(jordanShiftMatrix n c, backwardMatrixSeq
(jordanShiftMatrix n c) (lastCoordVec n hn) η 0)` is controllable for `1 ≤ n`. -/
theorem isControllable_jordanShiftMatrix_of_not_mem_polyRootSet {n m k : ℕ} (hn : 1 ≤ n)
    {η : Fin k → Fin m → ℝ} {c : ℝ} (hc : (c : ℂ) ∉ polyRootSet η) :
    IsControllable (jordanShiftMatrix n c)
      (backwardMatrixSeq (jordanShiftMatrix n c) (lastCoordVec n hn) η 0) := by
  have hex_coord : ∃ a : Fin m, (coordPoly η a).eval c ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hc
    rw [mem_polyRootSet_iff]
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have ha : (coordPoly η a).eval₂ (RingHom.id ℝ) c = 0 := hall a
    rw [coordPoly, eval₂_finset_sum_poly] at ha
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      RingHom.id_apply] at ha
    have haℂ : ((∑ x : Fin k, η x a * c ^ (x : ℕ) : ℝ) : ℂ) = 0 := by exact_mod_cast ha
    simpa [mul_comm] using haℂ
  obtain ⟨a₀, ha₀⟩ := hex_coord
  let A := jordanShiftMatrix n c
  let ζ := lastCoordVec n hn
  let B := backwardMatrixSeq A ζ η 0
  let Q : ℝ[X] := coordPoly η a₀
  have hB_col : (fun r : Fin n ↦ B r a₀) = Polynomial.aeval A Q *ᵥ ζ := by
    have hsum := backwardMatrixSeq_eq_sum (i := 0) A ζ η
    have hIco : Finset.Ico 0 k = Finset.range k := Nat.Ico_zero_eq_range k
    ext row
    have hrow := congrFun (congrFun hsum row) a₀
    dsimp [B, Q, coordPoly]
    rw [hrow, hIco, Matrix.sum_apply,
      ← Fin.sum_univ_eq_sum_range _ k,
      Polynomial.aeval_def, eval₂_finset_sum_poly, sum_mulVec, Finset.sum_apply row]
    refine Finset.sum_congr rfl fun (i : Fin k) _ ↦ ?_
    simp only [Fin.is_lt, ↓reduceDIte, tsub_zero, Fin.eta, Polynomial.eval₂_mul',
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Matrix.mul_apply, outerVecMat_apply,
      Matrix.mulVec, dotProduct, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun (mid : Fin n) _ ↦ by ring
  have hcop : IsCoprime Q ((Polynomial.X - Polynomial.C c) ^ n) := by
    refine IsCoprime.pow_right ?_
    have hdvd_lin : EuclideanDomain.gcd Q (Polynomial.X - Polynomial.C c) ∣
        (Polynomial.X - Polynomial.C c) := EuclideanDomain.gcd_dvd_right Q _
    rcases (Polynomial.irreducible_X_sub_C c).dvd_iff.mp hdvd_lin with hu | hassoc
    · obtain ⟨u, hu_eq⟩ := hu
      have hbez := EuclideanDomain.gcd_eq_gcd_ab Q (Polynomial.X - Polynomial.C c)
      refine ⟨(↑u⁻¹ : ℝ[X]) * EuclideanDomain.gcdA Q (Polynomial.X - Polynomial.C c),
        (↑u⁻¹ : ℝ[X]) * EuclideanDomain.gcdB Q (Polynomial.X - Polynomial.C c), ?_⟩
      calc
        (↑u⁻¹ : ℝ[X]) * EuclideanDomain.gcdA Q (Polynomial.X - Polynomial.C c) * Q +
            (↑u⁻¹ : ℝ[X]) * EuclideanDomain.gcdB Q (Polynomial.X - Polynomial.C c) *
              (Polynomial.X - Polynomial.C c)
          = (↑u⁻¹ : ℝ[X]) *
              (Q * EuclideanDomain.gcdA Q (Polynomial.X - Polynomial.C c) +
                (Polynomial.X - Polynomial.C c) *
                  EuclideanDomain.gcdB Q (Polynomial.X - Polynomial.C c)) := by ring
        _ = (↑u⁻¹ : ℝ[X]) * (u : ℝ[X]) := by rw [← hbez, hu_eq]
        _ = 1 := Units.inv_mul u
    · exfalso
      have hdvdQ : (Polynomial.X - Polynomial.C c) ∣ Q :=
        hassoc.dvd.trans (EuclideanDomain.gcd_dvd_left Q _)
      exact ha₀ (Polynomial.dvd_iff_isRoot.mp hdvdQ)
  rcases hcop with ⟨U, V, hUV⟩
  have hnilp : (A - c • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ n = 0 := by
    have hsub : A - c • (1 : Matrix (Fin n) (Fin n) ℝ) = upperShiftMatrix n := by
      dsimp [A]
      rw [jordanShiftMatrix_eq_smul_one_add, add_sub_cancel_left]
    rw [hsub, upperShiftMatrix_pow_card_eq_zero hn]
  have haev_nilp : Polynomial.aeval A ((Polynomial.X - Polynomial.C c) ^ n) = 0 := by
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact hnilp
  have hinv : Polynomial.aeval A U * Polynomial.aeval A Q = 1 := by
    have h1 := congrArg (Polynomial.aeval A) hUV
    rw [map_add, map_mul, map_mul, map_one, haev_nilp, mul_zero, add_zero] at h1
    exact h1
  have hζ_eq : ζ = Polynomial.aeval A U *ᵥ (fun r : Fin n ↦ B r a₀) := by
    rw [hB_col, mulVec_mulVec, hinv, one_mulVec]
  rw [isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hx_ctrl : x ∈ reachableSubmodule A (Matrix.replicateCol (Fin 1) ζ) := by
    have hctrlA : IsControllable A (Matrix.replicateCol (Fin 1) ζ) :=
      isControllable_jordanShiftMatrix hn c
    rw [isControllable_iff, Submodule.eq_top_iff'] at hctrlA
    exact hctrlA x
  rw [reachableSubmodule_def] at hx_ctrl ⊢
  have hsub_reach :
      (⨆ r : ℕ, LinearMap.range ((A ^ r * Matrix.replicateCol (Fin 1) ζ).mulVecLin)) ≤
        ⨆ r : ℕ, LinearMap.range ((A ^ r * B).mulVecLin) := by
    refine iSup_le fun r ↦ ?_
    rintro _ ⟨w, rfl⟩
    have hw : (A ^ r * Matrix.replicateCol (Fin 1) ζ).mulVecLin w = w 0 • ((A ^ r) *ᵥ ζ) := by
      ext row
      simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.replicateCol_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    rw [hw]
    refine Submodule.smul_mem _ (w 0) ?_
    rw [hζ_eq, mulVec_mulVec,
      Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Matrix.mul_sum, sum_mulVec]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hterm :
        (A ^ r * (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (U.coeff j) * A ^ j)) *ᵥ
          (fun row : Fin n ↦ B row a₀) =
          U.coeff j • ((A ^ (r + j) * B) *ᵥ Pi.single a₀ (1 : ℝ)) := by
      ext row
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul,
        Pi.smul_apply, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        pow_add]
      refine Finset.sum_congr rfl fun mid _ ↦ Finset.sum_congr rfl fun col _ ↦ ?_
      ring
    rw [hterm]
    exact Submodule.smul_mem _ _
      (le_iSup (fun s : ℕ ↦ LinearMap.range ((A ^ s * B).mulVecLin)) (r + j)
        ⟨Pi.single a₀ 1, rfl⟩)
  exact hsub_reach hx_ctrl

end RootSetAndControllability

/-! ### Single-input spectral invertibility -/

section SingleInputSpectral

/-- For `m = 1`, if `spec A ∩ Λ(η) = ∅`, then `∑_{i=0}^{k-1} η_i A^i` is invertible (`IsUnit`). -/
theorem isUnit_aeval_of_disjoint_complexSpectrum {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η : Fin k → Fin 1 → ℝ}
    (hdisj : Disjoint (complexSpectrum A) (polyRootSet η)) :
    IsUnit (Polynomial.aeval A (coordPoly η 0)) := by
  let P : ℝ[X] := coordPoly η 0
  let Pℂ : ℂ[X] := P.map (algebraMap ℝ ℂ)
  let χℂ : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
  have hχℂ_ne : χℂ ≠ 0 := Polynomial.map_ne_zero A.charpoly_monic.ne_zero
  have hno_common : ∀ z : ℂ, ¬ (Pℂ.IsRoot z ∧ χℂ.IsRoot z) := by
    intro z ⟨hPz, hχz⟩
    have hz_spec : z ∈ complexSpectrum A := by
      have h1 : (A.charpoly.map (algebraMap ℝ ℂ)).eval z = 0 := hχz
      rw [Polynomial.eval_map_algebraMap] at h1
      exact h1
    have hz_root : z ∈ polyRootSet η := by
      rw [mem_polyRootSet_iff]
      ext a
      fin_cases a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hPz' : Pℂ.eval z = 0 := hPz
      rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_def] at hPz'
      dsimp [P, coordPoly] at hPz'
      rw [eval₂_finset_sum_poly] at hPz'
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
        Polynomial.eval₂_X] at hPz'
      simpa [mul_comm] using hPz'
    exact Set.disjoint_left.mp hdisj hz_spec hz_root
  let g : ℂ[X] := EuclideanDomain.gcd Pℂ χℂ
  have hg_ne : g ≠ 0 := fun hg0 ↦ hχℂ_ne (EuclideanDomain.gcd_eq_zero_iff.mp hg0).2
  have hg_unit : IsUnit g := by
    by_contra hnu
    have hdeg := Polynomial.degree_pos_of_ne_zero_of_nonunit hg_ne hnu
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g (ne_of_gt hdeg)
    exact hno_common z
      ⟨(Polynomial.dvd_iff_isRoot.mp ((Polynomial.dvd_iff_isRoot.mpr hz).trans
          (EuclideanDomain.gcd_dvd_left Pℂ χℂ))),
       (Polynomial.dvd_iff_isRoot.mp ((Polynomial.dvd_iff_isRoot.mpr hz).trans
          (EuclideanDomain.gcd_dvd_right Pℂ χℂ)))⟩
  have hcopℂ : IsCoprime Pℂ χℂ := by
    obtain ⟨u, hu_eq⟩ := hg_unit
    have hbez := EuclideanDomain.gcd_eq_gcd_ab Pℂ χℂ
    refine ⟨(↑u⁻¹ : ℂ[X]) * EuclideanDomain.gcdA Pℂ χℂ,
      (↑u⁻¹ : ℂ[X]) * EuclideanDomain.gcdB Pℂ χℂ, ?_⟩
    calc
      (↑u⁻¹ : ℂ[X]) * EuclideanDomain.gcdA Pℂ χℂ * Pℂ +
          (↑u⁻¹ : ℂ[X]) * EuclideanDomain.gcdB Pℂ χℂ * χℂ
        = (↑u⁻¹ : ℂ[X]) *
            (Pℂ * EuclideanDomain.gcdA Pℂ χℂ + χℂ * EuclideanDomain.gcdB Pℂ χℂ) := by ring
      _ = (↑u⁻¹ : ℂ[X]) * (u : ℂ[X]) := by rw [← hbez, hu_eq]
      _ = 1 := Units.inv_mul u
  have hcop : IsCoprime P A.charpoly :=
    (Polynomial.isCoprime_map (f := algebraMap ℝ ℂ)).mp hcopℂ
  rcases hcop with ⟨U, V, hUV⟩
  have h1 : Polynomial.aeval A U * Polynomial.aeval A P = 1 := by
    have h := congrArg (Polynomial.aeval A) hUV
    rw [map_add, map_mul, map_mul, map_one, Matrix.aeval_self_charpoly A, mul_zero, add_zero] at h
    exact h
  have h2 : Polynomial.aeval A P * Polynomial.aeval A U = 1 := by
    have hUV' : P * U + V * A.charpoly = 1 := by rwa [mul_comm U P] at hUV
    have h := congrArg (Polynomial.aeval A) hUV'
    rw [map_add, map_mul, map_mul, map_one, Matrix.aeval_self_charpoly A, mul_zero, add_zero] at h
    exact h
  exact ⟨⟨Polynomial.aeval A P, Polynomial.aeval A U, h2, h1⟩, rfl⟩

end SingleInputSpectral

end Papers.arxiv_2503_12489
