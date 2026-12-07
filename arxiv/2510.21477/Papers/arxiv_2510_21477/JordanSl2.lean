module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junseo Ko, "Odd nilpotent element and
   \mathfrak{osp}(1|2)-subalgebra in \mathfrak{gl}(m|n)", arXiv:2510.21477 (v2),
   https://arxiv.org/abs/2510.21477v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.LinearAlgebra.End.JordanChain.Shift

/-!
# Jordan Canonical Form and Explicit $\mathfrak{sl}_2$-Triples in $\mathfrak{sl}_n$

Formalization of the second half of Section 2.2 (Jordan canonical form, Proposition 1, and the
$\mathfrak{sl}_3$ example) of Junseo Ko, *Odd nilpotent element and
$\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*, `arXiv:2510.21477v2`.

## Main declarations

- `Papers.arxiv_2510_21477.jordanBlockMatrix`,
  `Papers.arxiv_2510_21477.jordanCanonicalMatrix`: nilpotent Jordan blocks and block-diagonal
  canonical matrices.
- `Papers.arxiv_2510_21477.isNilpotent_sl_iff_exists_jordanCanonicalMatrix`,
  `Papers.arxiv_2510_21477.jordanCanonicalMatrix_partition_unique`: existence and partition
  uniqueness of Jordan canonical form in $\mathfrak{sl}_n$.
- `Papers.arxiv_2510_21477.diagSl2HBlock`, `Papers.arxiv_2510_21477.subdiagSl2FBlock`,
  `Papers.arxiv_2510_21477.subdiagSl2FBlock_recurrence`,
  `Papers.arxiv_2510_21477.jordanSl2H`, `Papers.arxiv_2510_21477.jordanSl2F`,
  `Papers.arxiv_2510_21477.isSl2Triple_jordanSl2`: Proposition 1 constructing an explicit
  $\mathfrak{sl}_2$-triple `(H, E, F)` for any Jordan canonical nilpotent matrix with a block
  of size `≥ 2`.
- `Papers.arxiv_2510_21477.sl3Example_isSl2Triple_complex`,
  `Papers.arxiv_2510_21477.sl3Example_isSl2Triple_rat`: the principal $\mathfrak{sl}_2$-triple
  in $\mathfrak{sl}_3$.

## Source correspondence

- `main.tex` (Section 2.2, lines 207–337).

## Formalization Notes

- In Proposition 1, the recurrence $b_j^i - b_{j-1}^i = (D_{d_i})_{jj}$ holds for $j = 1$ under
  the convention $b_0^i = 0$ (and directly for $j \ge 2$), and `(H, E, F)` forms an `IsSl2Triple`
  precisely when some block satisfies `2 ≤ d i` (so `H ≠ 0`).
-/

public section

namespace Papers.arxiv_2510_21477

open LieAlgebra Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

section JordanCanonicalForm

/-- The `d × d` nilpotent Jordan block matrix `Matrix.upperJordanBlock d (0 : K)`. -/
public abbrev jordanBlockMatrix (K : Type*) [Semiring K] (d : ℕ) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.upperJordanBlock d 0

/-- Identification of `jordanBlockMatrix K d` with `Matrix.upperJordanBlock d 0`. -/
theorem jordanBlockMatrix_eq_upperJordanBlock (K : Type*) [Semiring K] (d : ℕ) :
    jordanBlockMatrix K d = Matrix.upperJordanBlock d 0 :=
  rfl

/-- Entry evaluation of `jordanBlockMatrix K d`. -/
theorem jordanBlockMatrix_apply (K : Type*) [Semiring K] (d : ℕ) (r c : Fin d) :
    jordanBlockMatrix K d r c = if r.1 + 1 = c.1 then 1 else 0 := by
  rw [jordanBlockMatrix_eq_upperJordanBlock, Matrix.upperJordanBlock_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · simp [hrc, eq_comm]

/-- Entry evaluation of powers `(jordanBlockMatrix K d) ^ m`. -/
theorem jordanBlockMatrix_pow_apply (K : Type*) [Semiring K] (d m : ℕ) (r c : Fin d) :
    (jordanBlockMatrix K d ^ m) r c = if r.1 + m = c.1 then 1 else 0 := by
  induction m generalizing r c with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : r = c
    · subst h; simp
    · simp [h, show r.1 ≠ c.1 from fun hv ↦ h (Fin.ext hv)]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, jordanBlockMatrix_apply]
    by_cases hrc : r.1 + (m + 1) = c.1
    · let mid : Fin d := ⟨r.1 + m, by omega⟩
      rw [Finset.sum_eq_single mid]
      · simp [show r.1 + m = mid.1 from rfl, show mid.1 + 1 = c.1 by dsimp [mid]; omega, hrc]
      · intro b _ hb; simp [show r.1 + m ≠ b.1 from fun h ↦ hb (Fin.ext h.symm)]
      · exact fun hnot ↦ absurd (Finset.mem_univ mid) hnot
    · simp only [hrc, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases h1 : r.1 + m = b.1
      · simp [h1, show b.1 + 1 ≠ c.1 by omega]
      · simp [h1]

/-- Any power `m ≥ d` annihilates `jordanBlockMatrix K d`. -/
theorem jordanBlockMatrix_pow_eq_zero_of_le (K : Type*) [Semiring K] {d m : ℕ} (h : d ≤ m) :
    jordanBlockMatrix K d ^ m = 0 := by
  ext r c; rw [jordanBlockMatrix_pow_apply, Matrix.zero_apply, ite_eq_right_iff]; omega

/-- Block-diagonal nilpotent Jordan canonical matrix of size `n = ∑ i, d i`, backed by
`Matrix.jordanNormalMatrix`. -/
public abbrev jordanCanonicalMatrix (K : Type*) [Semiring K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) : Matrix (Fin n) (Fin n) K :=
  Matrix.jordanNormalMatrix d (fun _ ↦ 0) hsum

/-- Identification of `jordanCanonicalMatrix K d hsum` with
`Matrix.jordanNormalMatrix d (fun _ ↦ 0) hsum`. -/
theorem jordanCanonicalMatrix_eq_jordanNormalMatrix (K : Type*) [Semiring K] {k n : ℕ}
    (d : Fin k → ℕ) (hsum : ∑ i, d i = n) :
    jordanCanonicalMatrix K d hsum = Matrix.jordanNormalMatrix d (fun _ ↦ 0) hsum :=
  rfl

/-- Entry formula for `jordanCanonicalMatrix` in sigma-block coordinates. -/
@[simp]
theorem jordanCanonicalMatrix_apply (K : Type*) [Semiring K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) (r c : Fin n) :
    jordanCanonicalMatrix K d hsum r c =
      Matrix.blockDiagonal' (fun i ↦ jordanBlockMatrix K (d i))
        ((finSigmaFinEquiv.trans (finCongr hsum)).symm r)
        ((finSigmaFinEquiv.trans (finCongr hsum)).symm c) := by
  rw [jordanCanonicalMatrix_eq_jordanNormalMatrix, Matrix.jordanNormalMatrix_def,
    Matrix.sigmaBlockDiag_def, Matrix.reindex_apply]
  rfl

/-- `jordanCanonicalMatrix K d hsum` is nilpotent. -/
theorem jordanCanonicalMatrix_isNilpotent (K : Type*) [Semiring K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) : IsNilpotent (jordanCanonicalMatrix K d hsum) := by
  refine ⟨n, ?_⟩
  let e : (Σ i : Fin k, Fin (d i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  change (Matrix.reindexRingEquiv K e
    (Matrix.blockDiagonal' fun i ↦ jordanBlockMatrix K (d i))) ^ n = 0
  rw [← map_pow, ← Matrix.blockDiagonal'_pow]
  have hpow : (fun i : Fin k ↦ jordanBlockMatrix K (d i)) ^ n = 0 := funext fun i ↦
    jordanBlockMatrix_pow_eq_zero_of_le K
      (hsum ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (Finset.mem_univ i))
  rw [hpow, Matrix.blockDiagonal'_zero, map_zero]

private lemma trace_reindex {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (e : m ≃ n) (M : Matrix m m R) : (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply]
  exact e.symm.sum_comp (fun i ↦ M i i)

/-- `jordanCanonicalMatrix K d hsum` has zero trace. -/
theorem jordanCanonicalMatrix_trace (K : Type*) [Semiring K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) : (jordanCanonicalMatrix K d hsum).trace = 0 := by
  rw [jordanCanonicalMatrix_eq_jordanNormalMatrix, Matrix.jordanNormalMatrix_def,
    Matrix.sigmaBlockDiag_def, trace_reindex, Matrix.trace_blockDiagonal']
  exact Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.trace, TauCeti.superdiagonalShift_apply]

private noncomputable def jordanRevStdBasis (K : Type*) [Field K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) : Basis (Σ i : Fin k, Fin (d i)) K (Fin n → K) :=
  ((Pi.basisFun K (Fin n)).reindex (finSigmaFinEquiv.trans (finCongr hsum)).symm).reindex
    (Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm)

private lemma jordanCanonicalMatrix_toLinAlgEquiv'_eq_chainShift {K : Type*} [Field K] {k n : ℕ}
    (d : Fin k → ℕ) (hsum : ∑ i, d i = n) :
    Matrix.toLinAlgEquiv' (jordanCanonicalMatrix K d hsum) =
      (jordanRevStdBasis K d hsum).chainShift := by
  let e : (Σ i : Fin k, Fin (d i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let b := jordanRevStdBasis K d hsum
  apply b.ext; intro ⟨i, r⟩
  rw [Module.Basis.chainShift_basis]
  have hb : ∀ a (s : Fin (d a)), b ⟨a, s⟩ = Pi.single (e ⟨a, Fin.rev s⟩) (1 : K) :=
    fun a s ↦ by simp [b, jordanRevStdBasis, e, Equiv.sigmaCongrRight]
  rw [hb i r]; change (jordanCanonicalMatrix K d hsum) *ᵥ Pi.single (e ⟨i, Fin.rev r⟩) 1 = _
  rw [Matrix.mulVec_single_one]
  split_ifs with hr
  · rw [hb i ⟨r.1 + 1, hr⟩]
    ext p; obtain ⟨⟨i', s'⟩, rfl⟩ := e.surjective p
    rw [Matrix.col_apply, jordanCanonicalMatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply, Pi.single_apply]
    by_cases hii' : i' = i
    · rcases hii' with rfl; simp only [↓reduceDIte, cast_eq, jordanBlockMatrix_apply]
      have := r.isLt; have := s'.isLt; have := Fin.val_rev r
      have hrev : (Fin.rev ⟨r.1 + 1, hr⟩ : Fin (d i')).1 = d i' - (r.1 + 1 + 1) := Fin.val_rev _
      by_cases hs : s'.1 + 1 = (Fin.rev r).1
      · have hse : (⟨i', s'⟩ : Σ a, Fin (d a)) = ⟨i', Fin.rev ⟨r.1 + 1, hr⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [Fin.val_rev] at hs ⊢; omega)))
        simp only [hs, ↓reduceIte, congrArg e hse]
      · have hne : e ⟨i', s'⟩ ≠ e ⟨i', Fin.rev ⟨r.1 + 1, hr⟩⟩ := fun h ↦ by
          have hv := congrArg (fun x ↦ (e.symm x).2.1) h
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hv
          simp only [Fin.val_rev] at hv; omega
        rw [ite_eq_right (fun h ↦ absurd h hs), ite_eq_right (fun h ↦ absurd h hne)]
    · simp only [hii', ↓reduceDIte]
      exact (ite_eq_right fun h ↦ by
        have hv := congrArg (fun x ↦ (e.symm x).1) h
        simp only [Equiv.symm_apply_apply] at hv; exact hii' hv).symm
  · ext p; obtain ⟨⟨i', s'⟩, rfl⟩ := e.surjective p
    rw [Matrix.col_apply, jordanCanonicalMatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply, Pi.zero_apply]
    by_cases hii' : i' = i
    · rcases hii' with rfl; simp only [↓reduceDIte, cast_eq, jordanBlockMatrix_apply]
      have := r.isLt; have := Fin.val_rev r
      exact ite_eq_right (fun h ↦ by exfalso; omega)
    · simp [hii']

/-- **Jordan canonical form** in `SpecialLinear.sl (Fin n) K`: `E` is nilpotent iff `E` is
`GL(Fin n, K)`-similar to `jordanCanonicalMatrix K d hsum` for some antitone positive partition
`d` of `n`. -/
theorem isNilpotent_sl_iff_exists_jordanCanonicalMatrix {K : Type*} [Field K] {n : ℕ}
    (E : SpecialLinear.sl (Fin n) K) :
    IsNilpotent (E : Matrix (Fin n) (Fin n) K) ↔
      ∃ (k : ℕ) (d : Fin k → ℕ) (_ : ∀ i, 0 < d i) (_ : Antitone d)
        (hsum : ∑ i, d i = n) (P : GL (Fin n) K),
        P.val * jordanCanonicalMatrix K d hsum * P⁻¹.val = (E : Matrix (Fin n) (Fin n) K) := by
  constructor
  · intro hE
    let T : Module.End K (Fin n → K) := Matrix.toLinAlgEquiv' (E : Matrix (Fin n) (Fin n) K)
    obtain ⟨ι, _, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis (hE.map Matrix.toLinAlgEquiv')
    let l := c.partition.parts.sort (· ≥ ·)
    let k := l.length
    let d : Fin k → ℕ := fun i ↦ l[i]
    have hd : ∀ i : Fin k, 0 < d i := fun i ↦
      c.partition.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem i.isLt))
    have hanti : Antitone d := fun i j hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _) i.1 j.1 i.2 j.2 hlt
    have hsum : ∑ i : Fin k, d i = n := by
      rw [show ∑ i : Fin k, d i = l.sum from Fin.sum_univ_getElem l,
        c.partition.sum_sort_parts, Module.finrank_fin_fun]
    have hofFn : List.ofFn d = l := List.ext_getElem (List.length_ofFn) fun i _ _ ↦ by simp [d]
    have hcard : ∀ a : ℕ,
        Fintype.card {i : Fin k // d i = a} = Fintype.card {j : ι // c.len j = a} := fun a ↦ by
      classical
      rw [Fintype.card_subtype, Fintype.card_subtype, ← c.count_partition_parts a]
      have hmap : (Finset.univ.val.map d).count a = l.count a := by
        rw [Fin.univ_val_map, hofFn, Multiset.coe_count]
      have h1 : (Finset.univ.filter fun i : Fin k ↦ d i = a).card = l.count a := by
        simpa [Multiset.count_map, ← Finset.filter_val, eq_comm (a := a)] using hmap
      exact h1.trans (by rw [← Multiset.coe_count, Multiset.sort_eq])
    let σ : Fin k ≃ ι := Equiv.ofFiberEquiv fun a ↦ Fintype.equivOfCardEq (hcard a)
    have hσ : ∀ i : Fin k, c.len (σ i) = d i := Equiv.ofFiberEquiv_map _
    let eσ : (Σ j : ι, Fin (c.len j)) ≃ (Σ i : Fin k, Fin (d i)) :=
      { toFun := fun p ↦
          ⟨σ.symm p.1, finCongr (by rw [← hσ (σ.symm p.1), Equiv.apply_symm_apply]) p.2⟩
        invFun := fun q ↦ ⟨σ q.1, finCongr (hσ q.1).symm q.2⟩
        left_inv := fun ⟨j, s⟩ ↦ Sigma.ext (σ.apply_symm_apply j)
          (Fin.heq_ext_iff (congrArg c.len (σ.apply_symm_apply j)) |>.mpr (by simp))
        right_inv := fun ⟨i, r⟩ ↦ Sigma.ext (σ.symm_apply_apply i)
          (Fin.heq_ext_iff (congrArg d (σ.symm_apply_apply i)) |>.mpr (by simp)) }
    let b₀ : Basis (Σ i : Fin k, Fin (d i)) K (Fin n → K) := c.basis.reindex eσ
    let bJ := jordanRevStdBasis K d hsum
    let Φ : (Fin n → K) ≃ₗ[K] (Fin n → K) := bJ.equiv b₀ (Equiv.refl _)
    have hΦ_conj : Φ.conj (Matrix.toLinAlgEquiv' (jordanCanonicalMatrix K d hsum)) = T := by
      apply b₀.ext; intro ⟨i, r⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [show Φ.symm (b₀ ⟨i, r⟩) = bJ ⟨i, r⟩ from by simp [Φ],
        jordanCanonicalMatrix_toLinAlgEquiv'_eq_chainShift, Module.Basis.chainShift_basis,
        Basis.reindex_apply]
      change Φ _ = T (c.basis ⟨σ i, finCongr (hσ i).symm r⟩)
      rw [c.apply_basis]
      simp only [show ((finCongr (hσ i).symm r).1 + 1 < c.len (σ i)) ↔ r.1 + 1 < d i by
        simp [hσ i]]
      by_cases hr : r.1 + 1 < d i
      · simp only [hr, ↓reduceDIte]
        rw [show Φ (bJ ⟨i, ⟨r.1 + 1, hr⟩⟩) = b₀ ⟨i, ⟨r.1 + 1, hr⟩⟩ from by simp [Φ],
          Basis.reindex_apply]
        rfl
      · simp [hr]
    let v := Pi.basisFun K (Fin n)
    have h1 : (Φ : (Fin n → K) →ₗ[K] (Fin n → K)) * (Φ.symm : (Fin n → K) →ₗ[K] (Fin n → K)) = 1 :=
      LinearMap.ext fun x ↦ Φ.apply_symm_apply x
    have h2 : (Φ.symm : (Fin n → K) →ₗ[K] (Fin n → K)) * (Φ : (Fin n → K) →ₗ[K] (Fin n → K)) = 1 :=
      LinearMap.ext fun x ↦ Φ.symm_apply_apply x
    let P : GL (Fin n) K :=
      ⟨LinearMap.toMatrix v v (Φ : (Fin n → K) →ₗ[K] (Fin n → K)),
       LinearMap.toMatrix v v (Φ.symm : (Fin n → K) →ₗ[K] (Fin n → K)),
       by rw [← LinearMap.toMatrix_mul, h1, LinearMap.toMatrix_one],
       by rw [← LinearMap.toMatrix_mul, h2, LinearMap.toMatrix_one]⟩
    refine ⟨k, d, hd, hanti, hsum, P, ?_⟩
    have htoMat : ∀ A : Matrix (Fin n) (Fin n) K,
        LinearMap.toMatrix v v (Matrix.toLinAlgEquiv' A : (Fin n → K) →ₗ[K] (Fin n → K)) = A :=
      fun A ↦ by ext i j; simp [v]
    have hcomp : ((Φ : (Fin n → K) →ₗ[K] (Fin n → K)) *
        (Matrix.toLinAlgEquiv' (jordanCanonicalMatrix K d hsum)) *
        (Φ.symm : (Fin n → K) →ₗ[K] (Fin n → K))) = T :=
      LinearMap.ext fun x ↦ LinearMap.congr_fun hΦ_conj x
    change LinearMap.toMatrix v v (Φ : (Fin n → K) →ₗ[K] (Fin n → K)) *
        jordanCanonicalMatrix K d hsum *
        LinearMap.toMatrix v v (Φ.symm : (Fin n → K) →ₗ[K] (Fin n → K)) = _
    rw [← htoMat (jordanCanonicalMatrix K d hsum), ← LinearMap.toMatrix_mul,
      ← LinearMap.toMatrix_mul, hcomp, htoMat]
  · rintro ⟨k, d, _, _, hsum, P, hEq⟩
    rw [← hEq]; obtain ⟨m, hm⟩ := jordanCanonicalMatrix_isNilpotent K d hsum; refine ⟨m, ?_⟩
    have hconj : ∀ t : ℕ, (P.val * jordanCanonicalMatrix K d hsum * P⁻¹.val) ^ t =
        P.val * jordanCanonicalMatrix K d hsum ^ t * P⁻¹.val := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, ih, pow_succ]
        calc (P.val * jordanCanonicalMatrix K d hsum ^ t * P⁻¹.val) *
              (P.val * jordanCanonicalMatrix K d hsum * P⁻¹.val)
            = P.val * jordanCanonicalMatrix K d hsum ^ t * (P⁻¹.val * P.val) *
                jordanCanonicalMatrix K d hsum * P⁻¹.val := by simp [Matrix.mul_assoc]
          _ = P.val * (jordanCanonicalMatrix K d hsum ^ t * jordanCanonicalMatrix K d hsum) *
                P⁻¹.val := by rw [P.inv_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
    rw [hconj m, hm, Matrix.mul_zero, Matrix.zero_mul]

/-- The sorted partition `d` of `n` in the Jordan canonical form of a nilpotent matrix `E` equals
`jordanPartition.parts.sort (· ≥ ·)`. -/
theorem jordanCanonicalMatrix_partition_eq_jordanPartition {K : Type*} [Field K] {n : ℕ}
    {E : Matrix (Fin n) (Fin n) K} (hE : IsNilpotent (Matrix.toLinAlgEquiv' E))
    {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, 0 < d i) (hanti : Antitone d)
    (hsum : ∑ i, d i = n) (P : GL (Fin n) K)
    (hconj : P.val * jordanCanonicalMatrix K d hsum * P⁻¹.val = E) :
    List.ofFn d = (Module.End.jordanPartition (Matrix.toLinAlgEquiv' E) hE).parts.sort (· ≥ ·) := by
  let b := jordanRevStdBasis K d hsum
  let TJ := Matrix.toLinAlgEquiv' (jordanCanonicalMatrix K d hsum)
  have hTJ : TJ = b.chainShift := jordanCanonicalMatrix_toLinAlgEquiv'_eq_chainShift d hsum
  let Q := Matrix.toLin'OfInv P.inv_mul P.mul_inv
  have hconj_end : Q.conj TJ = Matrix.toLinAlgEquiv' E := by
    apply LinearMap.toMatrixAlgEquiv'.injective; ext r s
    simp only [LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conj_apply]
    change (P.val *ᵥ (jordanCanonicalMatrix K d hsum *ᵥ (P⁻¹.val *ᵥ Pi.single s 1))) r =
      (E *ᵥ Pi.single s 1) r
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj]
  have hTJ_nil : IsNilpotent TJ :=
    (jordanCanonicalMatrix_isNilpotent K d hsum).map Matrix.toLinAlgEquiv'
  have h1 := (Module.End.exists_linearEquiv_conj_eq_iff_jordanPartition_parts_eq TJ
    (Matrix.toLinAlgEquiv' E) hTJ_nil hE).mp ⟨Q, hconj_end⟩
  have h2 := (Module.End.exists_linearEquiv_conj_eq_iff_jordanPartition_parts_eq TJ
    b.chainShift hTJ_nil b.isNilpotent_chainShift).mp ⟨LinearEquiv.refl K _, hTJ⟩
  have hparts : (Module.End.jordanPartition (Matrix.toLinAlgEquiv' E) hE).parts =
      Finset.univ.val.map d := by rw [← h1, h2]; exact b.jordanPartition_chainShift_parts hd
  have hsort : List.Pairwise (· ≥ ·) (List.ofFn d) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [List.getElem_ofFn]; exact hanti hij.le
  rw [hparts, Fin.univ_val_map]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    hsort (Multiset.pairwise_sort _ (· ≥ ·))
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (List.ofFn d : Multiset ℕ) (· ≥ ·)).symm)

/-- **Uniqueness of the Jordan partition**: any two antitone positive partitions realizing `E` as
a `GL`-conjugate of `jordanCanonicalMatrix` are identical. -/
theorem jordanCanonicalMatrix_partition_unique {K : Type*} [Field K] {n : ℕ}
    {E : SpecialLinear.sl (Fin n) K}
    {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ) (hd₁ : ∀ i, 0 < d₁ i) (hanti₁ : Antitone d₁)
    (hsum₁ : ∑ i, d₁ i = n) (P₁ : GL (Fin n) K)
    (h₁ : P₁.val * jordanCanonicalMatrix K d₁ hsum₁ * P₁⁻¹.val = (E : Matrix (Fin n) (Fin n) K))
    (d₂ : Fin k₂ → ℕ) (hd₂ : ∀ i, 0 < d₂ i) (hanti₂ : Antitone d₂)
    (hsum₂ : ∑ i, d₂ i = n) (P₂ : GL (Fin n) K)
    (h₂ : P₂.val * jordanCanonicalMatrix K d₂ hsum₂ * P₂⁻¹.val = (E : Matrix (Fin n) (Fin n) K)) :
    List.ofFn d₁ = List.ofFn d₂ := by
  have hE_nil : IsNilpotent (E : Matrix (Fin n) (Fin n) K) :=
    (isNilpotent_sl_iff_exists_jordanCanonicalMatrix E).mpr ⟨k₁, d₁, hd₁, hanti₁, hsum₁, P₁, h₁⟩
  have hE : IsNilpotent (Matrix.toLinAlgEquiv' (E : Matrix (Fin n) (Fin n) K)) :=
    hE_nil.map Matrix.toLinAlgEquiv'
  rw [jordanCanonicalMatrix_partition_eq_jordanPartition hE d₁ hd₁ hanti₁ hsum₁ P₁ h₁,
    jordanCanonicalMatrix_partition_eq_jordanPartition hE d₂ hd₂ hanti₂ hsum₂ P₂ h₂]

/-- Equivalence relation on nilpotent elements of `SpecialLinear.sl (Fin n) K` under
`GL (Fin n) K`-similarity (`P * E * P⁻¹`). -/
def nilpotentSlGLSetoid (K : Type*) [Field K] (n : ℕ) :
    Setoid { E : SpecialLinear.sl (Fin n) K //
      IsNilpotent (E : Matrix (Fin n) (Fin n) K) } where
  r E₁ E₂ := ∃ P : GL (Fin n) K, P.val * E₁.1.val * P⁻¹.val = E₂.1.val
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨P, hP⟩ ↦ ⟨P⁻¹, by
        rw [← hP, inv_inv]
        simp [Matrix.mul_assoc]⟩
      trans := fun {E₁ _ _} ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ ↦ ⟨P₂ * P₁, by
        rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
        calc P₂.val * P₁.val * E₁.1.val * (P₁⁻¹.val * P₂⁻¹.val)
            = P₂.val * (P₁.val * E₁.1.val * P₁⁻¹.val) * P₂⁻¹.val := by simp [Matrix.mul_assoc]
          _ = _ := by rw [h₁, h₂]⟩ }

/-- Equivalence relation on nilpotent elements of `SpecialLinear.sl (Fin n) K` under
`SpecialLinearGroup (Fin n) K`-conjugacy. -/
def nilpotentSlSLSetoid (K : Type*) [Field K] (n : ℕ) :
    Setoid { E : SpecialLinear.sl (Fin n) K //
      IsNilpotent (E : Matrix (Fin n) (Fin n) K) } where
  r E₁ E₂ := ∃ P : Matrix.SpecialLinearGroup (Fin n) K,
    P.toGL.val * E₁.1.val * P.toGL⁻¹.val = E₂.1.val
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨P, hP⟩ ↦ ⟨P⁻¹, by
        rw [map_inv, ← hP, inv_inv]
        simp [Matrix.mul_assoc]⟩
      trans := fun {E₁ _ _} ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ ↦ ⟨P₂ * P₁, by
        rw [map_mul, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
        calc P₂.toGL.val * P₁.toGL.val * E₁.1.val * (P₁.toGL⁻¹.val * P₂.toGL⁻¹.val)
            = P₂.toGL.val * (P₁.toGL.val * E₁.1.val * P₁.toGL⁻¹.val) * P₂.toGL⁻¹.val := by
              simp [Matrix.mul_assoc]
          _ = _ := by rw [h₁, h₂]⟩ }

/-- `jordanCanonicalMatrix K d hsum` has trace zero and hence lies in `SpecialLinear.sl`. -/
theorem jordanCanonicalMatrix_mem_sl (K : Type*) [CommRing K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) : jordanCanonicalMatrix K d hsum ∈ SpecialLinear.sl (Fin n) K :=
  (SpecialLinear.mem_sl_iff).mpr (jordanCanonicalMatrix_trace K d hsum)

private lemma jordanCanonicalMatrix_congr (K : Type*) [Semiring K] {k₁ k₂ n : ℕ}
    (d₁ : Fin k₁ → ℕ) (d₂ : Fin k₂ → ℕ) (hsum₁ : ∑ i, d₁ i = n) (hsum₂ : ∑ i, d₂ i = n)
    (hlen : k₁ = k₂) (hd : ∀ i : Fin k₁, d₁ i = d₂ (i.cast hlen)) :
    jordanCanonicalMatrix K d₁ hsum₁ = jordanCanonicalMatrix K d₂ hsum₂ := by
  subst hlen
  have hd' : d₁ = d₂ := funext hd
  subst hd'
  rfl

private lemma ofFn_eq_implies_eq {α : Type*} {k : ℕ} (d : Fin k → α) (l : List α)
    (h : List.ofFn d = l) :
    ∃ hlen : k = l.length, ∀ i : Fin k, d i = l[i.cast hlen] := by
  subst h
  exact ⟨(List.length_ofFn).symm, fun i ↦ by simp⟩

private noncomputable def nilpotentSlPartition {K : Type*} [Field K] {n : ℕ}
    (E : { E : SpecialLinear.sl (Fin n) K // IsNilpotent (E : Matrix (Fin n) (Fin n) K) }) :
    Nat.Partition n :=
  let p := Module.End.jordanPartition (Matrix.toLinAlgEquiv' E.1.val)
    (E.2.map Matrix.toLinAlgEquiv')
  { parts := p.parts
    parts_pos := p.parts_pos
    parts_sum := by rw [p.parts_sum, Module.finrank_fin_fun] }

private noncomputable def partitionJordanRep (K : Type*) [Field K] {n : ℕ}
    (p : Nat.Partition n) :
    { E : SpecialLinear.sl (Fin n) K // IsNilpotent (E : Matrix (Fin n) (Fin n) K) } :=
  let l := p.parts.sort (· ≥ ·)
  let d : Fin l.length → ℕ := fun i ↦ l[i]
  have hsum : ∑ i, d i = n := (Fin.sum_univ_getElem l).trans p.sum_sort_parts
  ⟨⟨jordanCanonicalMatrix K d hsum, jordanCanonicalMatrix_mem_sl K d hsum⟩,
    jordanCanonicalMatrix_isNilpotent K d hsum⟩

private lemma nilpotentSlPartition_congr {K : Type*} [Field K] {n : ℕ}
    (E₁ E₂ : { E : SpecialLinear.sl (Fin n) K // IsNilpotent (E : Matrix (Fin n) (Fin n) K) })
    (h : (nilpotentSlGLSetoid K n).r E₁ E₂) :
    nilpotentSlPartition E₁ = nilpotentSlPartition E₂ := by
  obtain ⟨P, hP⟩ := h
  ext1
  dsimp only [nilpotentSlPartition]
  let Q := Matrix.toLin'OfInv P.inv_mul P.mul_inv
  have hconj : Q.conj (Matrix.toLinAlgEquiv' E₁.1.val) = Matrix.toLinAlgEquiv' E₂.1.val := by
    apply LinearMap.toMatrixAlgEquiv'.injective; ext r s
    simp only [LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conj_apply]
    change (P.val *ᵥ (E₁.1.val *ᵥ (P⁻¹.val *ᵥ Pi.single s 1))) r =
      (E₂.1.val *ᵥ Pi.single s 1) r
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP]
  exact (Module.End.exists_linearEquiv_conj_eq_iff_jordanPartition_parts_eq _ _
    (E₁.2.map Matrix.toLinAlgEquiv') (E₂.2.map Matrix.toLinAlgEquiv')).mp ⟨Q, hconj⟩

private lemma partitionJordanRep_rel {K : Type*} [Field K] {n : ℕ}
    (E : { E : SpecialLinear.sl (Fin n) K // IsNilpotent (E : Matrix (Fin n) (Fin n) K) }) :
    (nilpotentSlGLSetoid K n).r (partitionJordanRep K (nilpotentSlPartition E)) E := by
  obtain ⟨k, d, hd, hanti, hsum, P, hP⟩ :=
    (isNilpotent_sl_iff_exists_jordanCanonicalMatrix E.1).mp E.2
  have hlist := jordanCanonicalMatrix_partition_eq_jordanPartition
    (E.2.map Matrix.toLinAlgEquiv') d hd hanti hsum P hP
  let l := (nilpotentSlPartition E).parts.sort (· ≥ ·)
  have hlist' : List.ofFn d = l := hlist
  obtain ⟨hlen, hd_eq⟩ := ofFn_eq_implies_eq d l hlist'
  let d₀ : Fin l.length → ℕ := fun i ↦ l[i]
  have hsum₀ : ∑ i, d₀ i = n :=
    (Fin.sum_univ_getElem l).trans (nilpotentSlPartition E).sum_sort_parts
  have hJ : jordanCanonicalMatrix K d₀ hsum₀ = jordanCanonicalMatrix K d hsum :=
    jordanCanonicalMatrix_congr K d₀ d hsum₀ hsum hlen.symm
      (fun i ↦ (hd_eq (i.cast hlen.symm)).symm)
  refine ⟨P, ?_⟩
  change P.val * jordanCanonicalMatrix K d₀ hsum₀ * P⁻¹.val = E.1.val
  rw [hJ, hP]

private lemma nilpotentSlPartition_partitionJordanRep (K : Type*) [Field K] {n : ℕ}
    (p : Nat.Partition n) :
    nilpotentSlPartition (partitionJordanRep K p) = p := by
  ext1
  dsimp only [nilpotentSlPartition, partitionJordanRep]
  let l := p.parts.sort (· ≥ ·)
  let d : Fin l.length → ℕ := fun i ↦ l[i]
  have hd : ∀ i : Fin l.length, 0 < d i := fun i ↦
    p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem i.isLt))
  have hanti : Antitone d := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _) i.1 j.1 i.2 j.2 hlt
  have hsum : ∑ i, d i = n := (Fin.sum_univ_getElem l).trans p.sum_sort_parts
  have hlist := jordanCanonicalMatrix_partition_eq_jordanPartition
    ((jordanCanonicalMatrix_isNilpotent K d hsum).map Matrix.toLinAlgEquiv')
    d hd hanti hsum 1 (by simp)
  have hofFn : List.ofFn d = l := List.ext_getElem (List.length_ofFn) fun i _ _ ↦ by simp [d]
  rw [hofFn] at hlist
  have hcoe := congrArg (fun xs : List ℕ ↦ (xs : Multiset ℕ)) hlist.symm
  simpa only [l, Multiset.sort_eq] using hcoe

/-- **Bijection between nilpotent $\mathrm{GL}_n(K)$-similarity classes in $\mathfrak{sl}_n(K)$
and partitions of $n$** (`main.tex`, Theorem lines 209–228). -/
noncomputable def nilpotentSlGLOrbitEquivPartition (K : Type*) [Field K] (n : ℕ) :
    Quotient (nilpotentSlGLSetoid K n) ≃ Nat.Partition n where
  toFun := Quotient.lift nilpotentSlPartition nilpotentSlPartition_congr
  invFun p := Quotient.mk (nilpotentSlGLSetoid K n) (partitionJordanRep K p)
  left_inv q := q.inductionOn fun E ↦ Quotient.sound (partitionJordanRep_rel E)
  right_inv p := nilpotentSlPartition_partitionJordanRep K p

/-- Over any algebraically closed field `K` (such as `ℂ`), $\mathrm{SL}_n(K)$-orbits of nilpotent
elements in $\mathfrak{sl}_n(K)$ are also in canonical bijection with `Nat.Partition n`
(`main.tex` Theorem lines 209–228). -/
noncomputable def nilpotentSlSLOrbitEquivPartition (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) :
    Quotient (nilpotentSlSLSetoid K n) ≃ Nat.Partition n :=
  ({ toFun := Quotient.lift (fun E ↦ Quotient.mk (nilpotentSlGLSetoid K n) E)
       (fun _ _ ⟨P, hP⟩ ↦ Quotient.sound ⟨P.toGL, hP⟩)
     invFun := Quotient.lift (fun E ↦ Quotient.mk (nilpotentSlSLSetoid K n) E)
       (fun E₁ E₂ ⟨P, hP⟩ ↦ Quotient.sound <| by
         by_cases hn0 : n = 0
         · subst hn0
           exact ⟨1, Subsingleton.elim _ _⟩
         · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
           obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (P.val.det)⁻¹ hn_pos
           have hc0 : c ≠ 0 := fun h0 ↦ by
             rw [h0, zero_pow hn0] at hc
             exact inv_ne_zero (Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit).ne_zero hc.symm
           let Qmat : Matrix (Fin n) (Fin n) K := c • P.val
           have hQdet : Qmat.det = 1 := by
             rw [Matrix.det_smul, Fintype.card_fin, hc, inv_mul_cancel₀
               (Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit).ne_zero]
           let Q : Matrix.SpecialLinearGroup (Fin n) K := ⟨Qmat, hQdet⟩
           let Qgl : GL (Fin n) K :=
             ⟨c • P.val, c⁻¹ • P⁻¹.val,
               by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
                    P.mul_inv],
               by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul,
                    P.inv_mul]⟩
           have hQgl : Q.toGL = Qgl := Units.ext rfl
           refine ⟨Q, ?_⟩
           rw [hQgl]
           change (c • P.val) * E₁.1.val * (c⁻¹ • P⁻¹.val) = E₂.1.val
           rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
             inv_mul_cancel₀ hc0, one_smul, hP])
     left_inv := fun q ↦ q.inductionOn fun _ ↦ rfl
     right_inv := fun q ↦ q.inductionOn fun _ ↦ rfl } :
    Quotient (nilpotentSlSLSetoid K n) ≃ Quotient (nilpotentSlGLSetoid K n)).trans
    (nilpotentSlGLOrbitEquivPartition K n)

end JordanCanonicalForm

section Proposition1

/-- Diagonal block `D_d` with `(r, r)` entry `(d : K) - 1 - 2 * r`. -/
def diagSl2HBlock (K : Type*) [Ring K] (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.diagonal fun r ↦ (d : K) - 1 - 2 * (r : K)

/-- Subdiagonal block `\tilde{J}_d` with `(r, r-1)` entry `(r : K) * (d - r)`. -/
def subdiagSl2FBlock (K : Type*) [Ring K] (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun r c ↦ if c.1 + 1 = r.1 then (r : K) * ((d : K) - (r : K)) else 0

/-- Entry evaluation of `diagSl2HBlock K d`. -/
@[simp, grind =]
theorem diagSl2HBlock_apply (K : Type*) [Ring K] (d : ℕ) (r c : Fin d) :
    diagSl2HBlock K d r c = if r = c then (d : K) - 1 - 2 * (r : K) else 0 := by
  simp [diagSl2HBlock, Matrix.diagonal_apply]

/-- Entry evaluation of `subdiagSl2FBlock K d`. -/
@[simp]
theorem subdiagSl2FBlock_apply (K : Type*) [Ring K] (d : ℕ) (r c : Fin d) :
    subdiagSl2FBlock K d r c = if c.1 + 1 = r.1 then (r : K) * ((d : K) - (r : K)) else 0 := by
  simp [subdiagSl2FBlock]

/-- Inductive recurrence for the subdiagonal entries of `subdiagSl2FBlock`: `b_1 = d - 1` and
`b_{r+1} - b_r = (D_d)_{r,r}` for `1 ≤ r`, `r + 1 < d`. -/
theorem subdiagSl2FBlock_recurrence (K : Type*) [CommRing K] (d : ℕ) :
    (∀ h1 : 1 < d,
      subdiagSl2FBlock K d ⟨1, h1⟩ ⟨0, Nat.zero_lt_of_lt h1⟩ =
        diagSl2HBlock K d ⟨0, Nat.zero_lt_of_lt h1⟩ ⟨0, Nat.zero_lt_of_lt h1⟩) ∧
    (∀ (r : ℕ) (hr : 1 ≤ r) (hr1 : r + 1 < d),
      subdiagSl2FBlock K d ⟨r + 1, hr1⟩ ⟨r, Nat.lt_of_succ_lt hr1⟩ -
          subdiagSl2FBlock K d ⟨r, Nat.lt_of_succ_lt hr1⟩ ⟨r - 1, by omega⟩ =
        diagSl2HBlock K d ⟨r, Nat.lt_of_succ_lt hr1⟩ ⟨r, Nat.lt_of_succ_lt hr1⟩) :=
  ⟨fun h1 ↦ by simp [subdiagSl2FBlock_apply, diagSl2HBlock_apply],
   fun r hr hr1 ↦ by
     simp only [subdiagSl2FBlock_apply, diagSl2HBlock_apply, ↓reduceIte,
       show r - 1 + 1 = r by omega]; push_cast; ring⟩

private lemma int_sum_diagSl2HBlock (d : ℕ) :
    (∑ r : Fin d, ((d : ℤ) - 1 - 2 * (r : ℤ))) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hsplit : (∑ i : Fin d, ((↑(d + 1) : ℤ) - 1 - 2 * (Fin.castSucc i : ℤ))) =
        ∑ i : Fin d, (((d : ℤ) - 1 - 2 * (i : ℤ)) + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_castSucc]; push_cast; ring
    rw [hsplit, Finset.sum_add_distrib, ih, zero_add]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Fin.val_last]
    push_cast; ring

/-- Trace of `diagSl2HBlock K d` vanishes. -/
theorem diagSl2HBlock_trace (K : Type*) [Ring K] (d : ℕ) : (diagSl2HBlock K d).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, diagSl2HBlock_apply, ↓reduceIte]
  have hcast : (∑ r : Fin d, ((d : K) - 1 - 2 * (r : K))) =
      ((∑ r : Fin d, ((d : ℤ) - 1 - 2 * (r : ℤ)) : ℤ) : K) := by push_cast; rfl
  rw [hcast, int_sum_diagSl2HBlock, Int.cast_zero]

/-- Trace of `subdiagSl2FBlock K d` vanishes. -/
theorem subdiagSl2FBlock_trace (K : Type*) [Ring K] (d : ℕ) : (subdiagSl2FBlock K d).trace = 0 := by
  simp [Matrix.trace, subdiagSl2FBlock_apply]

/-- Single-block commutator identity `[J_d, \tilde{J}_d] = D_d`. -/
theorem jordanBlock_bracket_ef (K : Type*) [CommRing K] (d : ℕ) :
    jordanBlockMatrix K d * subdiagSl2FBlock K d -
      subdiagSl2FBlock K d * jordanBlockMatrix K d = diagSl2HBlock K d := by
  ext r c; rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagSl2HBlock_apply]
  have hJF : (∑ k : Fin d, jordanBlockMatrix K d r k * subdiagSl2FBlock K d k c) =
      if r = c then ((r.1 + 1 : ℕ) : K) * ((d : K) - ((r.1 + 1 : ℕ) : K)) else 0 := by
    by_cases hr1 : r.1 + 1 < d
    · let k₀ : Fin d := ⟨r.1 + 1, hr1⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [jordanBlockMatrix_apply, show r.1 + 1 = k₀.1 from rfl, ↓reduceIte, one_mul,
          subdiagSl2FBlock_apply]
        by_cases hrc : r = c
        · subst hrc; simp [k₀]
        · simp [hrc, show c.1 + 1 ≠ k₀.1 from fun h ↦ hrc (Fin.ext (by dsimp [k₀] at h; omega))]
      · intro k _ hk
        rw [jordanBlockMatrix_apply]
        simp [show r.1 + 1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
      · exact fun hnot ↦ absurd (Finset.mem_univ k₀) hnot
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [jordanBlockMatrix_apply]; simp [show r.1 + 1 ≠ k.1 by omega]]
      split_ifs with hrc <;> [simp [show r.1 + 1 = d by omega]; rfl]
  have hFJ : (∑ k : Fin d, subdiagSl2FBlock K d r k * jordanBlockMatrix K d k c) =
      if r = c then (r : K) * ((d : K) - (r : K)) else 0 := by
    by_cases hc0 : 0 < c.1
    · let k₀ : Fin d := ⟨c.1 - 1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have h1 : k₀.1 + 1 = c.1 := by dsimp [k₀]; omega
        simp only [jordanBlockMatrix_apply, h1, ↓reduceIte, mul_one, subdiagSl2FBlock_apply]
        by_cases hrc : r = c
        · subst hrc; simp
        · simp [hrc, show c.1 ≠ r.1 from fun h ↦ hrc (Fin.ext h.symm)]
      · intro k _ hk
        rw [jordanBlockMatrix_apply]
        simp [show k.1 + 1 ≠ c.1 from fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))]
      · exact fun hnot ↦ absurd (Finset.mem_univ k₀) hnot
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [jordanBlockMatrix_apply]; simp [show k.1 + 1 ≠ c.1 by omega]]
      split_ifs with hrc
      · subst hrc; simp [show r.1 = 0 by omega]
      · rfl
  rw [hJF, hFJ]; split_ifs with hrc <;> [push_cast; rw [sub_zero]]; ring

/-- Single-block commutator identity `[D_d, J_d] = 2 • J_d`. -/
theorem jordanBlock_bracket_he (K : Type*) [CommRing K] (d : ℕ) :
    diagSl2HBlock K d * jordanBlockMatrix K d -
      jordanBlockMatrix K d * diagSl2HBlock K d = (2 : K) • jordanBlockMatrix K d := by
  ext r c
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagSl2HBlock,
    Matrix.diagonal_mul, Matrix.mul_diagonal, jordanBlockMatrix_apply]
  split_ifs with h
  · have h' : (c : ℕ) = r.1 + 1 := h.symm; rw [h']; push_cast; ring
  · simp

/-- Single-block commutator identity `[D_d, \tilde{J}_d] = -(2 • \tilde{J}_d)`. -/
theorem jordanBlock_bracket_hf (K : Type*) [CommRing K] (d : ℕ) :
    diagSl2HBlock K d * subdiagSl2FBlock K d -
      subdiagSl2FBlock K d * diagSl2HBlock K d = -((2 : K) • subdiagSl2FBlock K d) := by
  ext r c
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, diagSl2HBlock,
    Matrix.diagonal_mul, Matrix.mul_diagonal, subdiagSl2FBlock_apply]
  split_ifs with h
  · have h' : (r : ℕ) = c.1 + 1 := h.symm; rw [h']; push_cast; ring
  · simp

/-- Block-diagonal semisimple partner `H_{[d_0, ..., d_{k-1}]}` for `jordanCanonicalMatrix`. -/
def jordanSl2H (K : Type*) [Ring K] {k n : ℕ} (d : Fin k → ℕ) (hsum : ∑ i, d i = n) :
    Matrix (Fin n) (Fin n) K :=
  let e : (Σ i : Fin k, Fin (d i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  Matrix.reindex e e (Matrix.blockDiagonal' fun i ↦ diagSl2HBlock K (d i))

/-- Block-diagonal nilnegative partner `F_{[d_0, ..., d_{k-1}]}` for `jordanCanonicalMatrix`. -/
def jordanSl2F (K : Type*) [Ring K] {k n : ℕ} (d : Fin k → ℕ) (hsum : ∑ i, d i = n) :
    Matrix (Fin n) (Fin n) K :=
  let e : (Σ i : Fin k, Fin (d i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  Matrix.reindex e e (Matrix.blockDiagonal' fun i ↦ subdiagSl2FBlock K (d i))

/-- Entry formula for `jordanSl2H` in sigma-block coordinates. -/
@[simp]
theorem jordanSl2H_apply (K : Type*) [Ring K] {k n : ℕ} (d : Fin k → ℕ) (hsum : ∑ i, d i = n)
    (r c : Fin n) :
    jordanSl2H K d hsum r c =
      Matrix.blockDiagonal' (fun i ↦ diagSl2HBlock K (d i))
        ((finSigmaFinEquiv.trans (finCongr hsum)).symm r)
        ((finSigmaFinEquiv.trans (finCongr hsum)).symm c) := by
  simp [jordanSl2H, Matrix.reindex_apply]

/-- Entry formula for `jordanSl2F` in sigma-block coordinates. -/
@[simp]
theorem jordanSl2F_apply (K : Type*) [Ring K] {k n : ℕ} (d : Fin k → ℕ) (hsum : ∑ i, d i = n)
    (r c : Fin n) :
    jordanSl2F K d hsum r c =
      Matrix.blockDiagonal' (fun i ↦ subdiagSl2FBlock K (d i))
        ((finSigmaFinEquiv.trans (finCongr hsum)).symm r)
        ((finSigmaFinEquiv.trans (finCongr hsum)).symm c) := by
  simp [jordanSl2F, Matrix.reindex_apply]

/-- `jordanSl2H K d hsum` has trace zero and hence lies in `SpecialLinear.sl`. -/
theorem jordanSl2H_mem_sl (K : Type*) [CommRing K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) : jordanSl2H K d hsum ∈ SpecialLinear.sl (Fin n) K := by
  rw [SpecialLinear.mem_sl_iff, jordanSl2H, trace_reindex, Matrix.trace_blockDiagonal']
  exact Finset.sum_eq_zero fun i _ ↦ diagSl2HBlock_trace K (d i)

/-- `jordanSl2F K d hsum` has trace zero and hence lies in `SpecialLinear.sl`. -/
theorem jordanSl2F_mem_sl (K : Type*) [CommRing K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) : jordanSl2F K d hsum ∈ SpecialLinear.sl (Fin n) K := by
  rw [SpecialLinear.mem_sl_iff, jordanSl2F, trace_reindex, Matrix.trace_blockDiagonal']
  exact Finset.sum_eq_zero fun i _ ↦ subdiagSl2FBlock_trace K (d i)

private lemma reindex_blockDiagonal'_bracket (K : Type*) [Ring K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) (A B C : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) K)
    (hABC : ∀ i, A i * B i - B i * A i = C i) :
    let e : (Σ i : Fin k, Fin (d i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
    Matrix.reindex e e (Matrix.blockDiagonal' A) *
        Matrix.reindex e e (Matrix.blockDiagonal' B) -
      Matrix.reindex e e (Matrix.blockDiagonal' B) *
        Matrix.reindex e e (Matrix.blockDiagonal' A) =
      Matrix.reindex e e (Matrix.blockDiagonal' C) := by
  let e : (Σ i : Fin k, Fin (d i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  change Matrix.reindexRingEquiv K e (Matrix.blockDiagonal' A) *
      Matrix.reindexRingEquiv K e (Matrix.blockDiagonal' B) -
      Matrix.reindexRingEquiv K e (Matrix.blockDiagonal' B) *
      Matrix.reindexRingEquiv K e (Matrix.blockDiagonal' A) =
    Matrix.reindexRingEquiv K e (Matrix.blockDiagonal' C)
  rw [← map_mul, ← map_mul, ← map_sub, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_sub]
  congr 1; ext ⟨i, r⟩ ⟨i', c⟩
  simp only [Matrix.blockDiagonal'_apply, Pi.sub_apply]
  split_ifs with h
  · subst h; simpa [Matrix.sub_apply] using congrArg (fun M : Matrix _ _ K ↦ M r c) (hABC i)
  · simp

/-- Matrix bracket identity `[E, F] = H` for the explicit Jordan $\mathfrak{sl}_2$-triple. -/
theorem jordanSl2_bracket_ef (K : Type*) [CommRing K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) :
    jordanCanonicalMatrix K d hsum * jordanSl2F K d hsum -
      jordanSl2F K d hsum * jordanCanonicalMatrix K d hsum = jordanSl2H K d hsum :=
  reindex_blockDiagonal'_bracket K d hsum _ _ _ fun i ↦ jordanBlock_bracket_ef K (d i)

private lemma blockDiagonal'_smul {o α : Type*} [DecidableEq o] [AddMonoid α] {m' n' : o → Type*}
    {R : Type*} [Monoid R] [DistribMulAction R α] (c : R) (M : ∀ i, Matrix (m' i) (n' i) α) :
    Matrix.blockDiagonal' (fun i ↦ c • M i) = c • Matrix.blockDiagonal' M := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.blockDiagonal'_apply, Matrix.smul_apply]
  split_ifs <;> simp

private lemma blockDiagonal'_neg {o α : Type*} [DecidableEq o] [AddGroup α] {m' n' : o → Type*}
    (M : ∀ i, Matrix (m' i) (n' i) α) :
    Matrix.blockDiagonal' (fun i ↦ -M i) = -Matrix.blockDiagonal' M := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.blockDiagonal'_apply, Matrix.neg_apply]
  split_ifs <;> simp

/-- Matrix bracket identity `[H, E] = 2 • E` for the explicit Jordan $\mathfrak{sl}_2$-triple. -/
theorem jordanSl2_bracket_he (K : Type*) [CommRing K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) :
    jordanSl2H K d hsum * jordanCanonicalMatrix K d hsum -
      jordanCanonicalMatrix K d hsum * jordanSl2H K d hsum =
      (2 : K) • jordanCanonicalMatrix K d hsum := by
  have h := reindex_blockDiagonal'_bracket K d hsum _ _ _ fun i ↦ jordanBlock_bracket_he K (d i)
  change jordanSl2H K d hsum * jordanCanonicalMatrix K d hsum -
      jordanCanonicalMatrix K d hsum * jordanSl2H K d hsum = _ at h
  rw [h, blockDiagonal'_smul (2 : K) (fun i ↦ jordanBlockMatrix K (d i))]; rfl

/-- Matrix bracket identity `[H, F] = -(2 • F)` for the explicit Jordan
$\mathfrak{sl}_2$-triple. -/
theorem jordanSl2_bracket_hf (K : Type*) [CommRing K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) :
    jordanSl2H K d hsum * jordanSl2F K d hsum -
      jordanSl2F K d hsum * jordanSl2H K d hsum = -((2 : K) • jordanSl2F K d hsum) := by
  have h := reindex_blockDiagonal'_bracket K d hsum _ _ _ fun i ↦ jordanBlock_bracket_hf K (d i)
  change jordanSl2H K d hsum * jordanSl2F K d hsum -
      jordanSl2F K d hsum * jordanSl2H K d hsum = _ at h
  rw [h, blockDiagonal'_neg, blockDiagonal'_smul (2 : K) (fun i ↦ subdiagSl2FBlock K (d i))]; rfl

/-- **Proposition 1** (`main.tex`, lines 230–308):
When some Jordan block has size `d i ≥ 2` over a characteristic-zero commutative ring `K`,
`(H, E, F)` forms an `IsSl2Triple` in `SpecialLinear.sl (Fin n) K`. -/
theorem isSl2Triple_jordanSl2 (K : Type*) [CommRing K] [CharZero K] {k n : ℕ} (d : Fin k → ℕ)
    (hsum : ∑ i, d i = n) (hblock : ∃ i, 2 ≤ d i) :
    IsSl2Triple
      (⟨jordanSl2H K d hsum, jordanSl2H_mem_sl K d hsum⟩ : SpecialLinear.sl (Fin n) K)
      ⟨jordanCanonicalMatrix K d hsum, jordanCanonicalMatrix_mem_sl K d hsum⟩
      ⟨jordanSl2F K d hsum, jordanSl2F_mem_sl K d hsum⟩ where
  h_ne_zero h0 := by
    obtain ⟨i, hi⟩ := hblock
    let e : (Σ j : Fin k, Fin (d j)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
    have hp := congrArg (fun A : SpecialLinear.sl (Fin n) K ↦ A.val (e ⟨i, ⟨0, by omega⟩⟩)
      (e ⟨i, ⟨0, by omega⟩⟩)) h0
    dsimp only at hp
    rw [jordanSl2H_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq,
      diagSl2HBlock_apply, ite_eq_left rfl, ZeroMemClass.coe_zero, Matrix.zero_apply] at hp
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hp
    have hdi : (d i : K) = ((1 : ℕ) : K) := by simpa using sub_eq_zero.mp hp
    have : d i = 1 := Nat.cast_injective hdi
    omega
  lie_e_f := Subtype.ext (jordanSl2_bracket_ef K d hsum)
  lie_h_e_nsmul := Subtype.ext <| by
    rw [SpecialLinear.sl_bracket, jordanSl2_bracket_he, ← Nat.cast_smul_eq_nsmul K 2]; rfl
  lie_h_f_nsmul := Subtype.ext <| by
    rw [SpecialLinear.sl_bracket, jordanSl2_bracket_hf, ← Nat.cast_smul_eq_nsmul K 2]; rfl

/-- **Proposition 1 (Sharp Necessary and Sufficient Form)**
(`main.tex`, lines 230–308):
for positive block sizes `hd : ∀ i, 0 < d i` over a characteristic-zero commutative ring `K`
(`[Nontrivial K]`), `(jordanSl2H K d hsum, jordanCanonicalMatrix K d hsum, jordanSl2F K d hsum)`
forms an `IsSl2Triple` in `SpecialLinear.sl (Fin n) K` if and only if some block has size
`2 ≤ d i` (equivalently `jordanCanonicalMatrix K d hsum ≠ 0`). -/
theorem isSl2Triple_jordanSl2_iff (K : Type*) [CommRing K] [CharZero K] {k n : ℕ}
    (d : Fin k → ℕ) (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = n) :
    IsSl2Triple
      (⟨jordanSl2H K d hsum, jordanSl2H_mem_sl K d hsum⟩ : SpecialLinear.sl (Fin n) K)
      ⟨jordanCanonicalMatrix K d hsum, jordanCanonicalMatrix_mem_sl K d hsum⟩
      ⟨jordanSl2F K d hsum, jordanSl2F_mem_sl K d hsum⟩ ↔ ∃ i, 2 ≤ d i := by
  refine ⟨fun ht ↦ ?_, isSl2Triple_jordanSl2 K d hsum⟩
  by_contra hnot
  push Not at hnot
  apply ht.h_ne_zero
  apply Subtype.ext
  ext r c
  change jordanSl2H K d hsum r c = 0
  rw [jordanSl2H_apply, Matrix.blockDiagonal'_apply]
  split_ifs with hblk
  · rw [diagSl2HBlock_apply]
    split_ifs with hrc
    · let a : ℕ := d ((finSigmaFinEquiv.trans (finCongr hsum)).symm r).1
      let b : ℕ := ((finSigmaFinEquiv.trans (finCongr hsum)).symm r).2.1
      have ha : a = 1 := by
        have := hd ((finSigmaFinEquiv.trans (finCongr hsum)).symm r).1
        have := hnot ((finSigmaFinEquiv.trans (finCongr hsum)).symm r).1
        dsimp only [a]; omega
      have hb : b = 0 := by
        have := ((finSigmaFinEquiv.trans (finCongr hsum)).symm r).2.isLt
        dsimp only [a, b] at ha ⊢; omega
      change (a : K) - 1 - 2 * (b : K) = 0
      rw [ha, hb]; simp
    · rfl
  · rfl

end Proposition1

section Sl3Example

/-- Nilpositive `3 × 3` matrix `e` for the principal $\mathfrak{sl}_2$-triple in
$\mathfrak{sl}_3(K)$. -/
def sl3ExampleE (K : Type*) [Semiring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 2 => 1 | _, _ => 0

/-- Semisimple `3 × 3` matrix `h` for the principal $\mathfrak{sl}_2$-triple in
$\mathfrak{sl}_3(K)$. -/
def sl3ExampleH (K : Type*) [Ring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 2, 2 => -2 | _, _ => 0

/-- Nilnegative `3 × 3` matrix `f` for the principal $\mathfrak{sl}_2$-triple in
$\mathfrak{sl}_3(K)$. -/
def sl3ExampleF (K : Type*) [Ring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match i, j with | 1, 0 => 2 | 2, 1 => 2 | _, _ => 0

private lemma sigmaFin1_symm (hsum : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3) (a : Fin 3) :
    ((finSigmaFinEquiv.trans (finCongr hsum)).symm a : (Σ i : Fin 1, Fin (![3] i))) =
      ⟨0, Fin.cast rfl a⟩ := by
  apply (finSigmaFinEquiv.trans (finCongr hsum)).injective; apply Fin.ext
  rw [Equiv.apply_symm_apply, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_one]
  rfl

/-- Identification of `sl3ExampleE K` with the `1`-block Jordan canonical form `[3]`. -/
theorem sl3ExampleE_eq_jordanCanonicalMatrix (K : Type*) [Semiring K]
    (hsum : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3 := by simp) :
    sl3ExampleE K = jordanCanonicalMatrix K ![3] hsum := by
  ext i j
  rw [jordanCanonicalMatrix_apply, sigmaFin1_symm hsum i, sigmaFin1_symm hsum j,
    Matrix.blockDiagonal'_apply_eq]
  dsimp only [sl3ExampleE]; rw [Matrix.of_apply, jordanBlockMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Identification of `sl3ExampleH K` with `jordanSl2H K ![3]`. -/
theorem sl3ExampleH_eq_jordanSl2H (K : Type*) [Ring K]
    (hsum : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3 := by simp) :
    sl3ExampleH K = jordanSl2H K ![3] hsum := by
  ext i j
  rw [jordanSl2H_apply, sigmaFin1_symm hsum i, sigmaFin1_symm hsum j,
    Matrix.blockDiagonal'_apply_eq]
  dsimp only [sl3ExampleH]; rw [Matrix.of_apply, diagSl2HBlock_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Identification of `sl3ExampleF K` with `jordanSl2F K ![3]`. -/
theorem sl3ExampleF_eq_jordanSl2F (K : Type*) [Ring K]
    (hsum : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3 := by simp) :
    sl3ExampleF K = jordanSl2F K ![3] hsum := by
  ext i j
  rw [jordanSl2F_apply, sigmaFin1_symm hsum i, sigmaFin1_symm hsum j,
    Matrix.blockDiagonal'_apply_eq]
  dsimp only [sl3ExampleF, subdiagSl2FBlock]; rw [Matrix.of_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The explicit `3 × 3` matrices `(sl3ExampleH ℂ, sl3ExampleE ℂ, sl3ExampleF ℂ)` form an
`IsSl2Triple` in `SpecialLinear.sl (Fin 3) ℂ`. -/
theorem sl3Example_isSl2Triple_complex :
    IsSl2Triple
      (⟨sl3ExampleH ℂ, by
        have hs : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3 := by simp
        rw [sl3ExampleH_eq_jordanSl2H ℂ hs]; exact jordanSl2H_mem_sl ℂ ![3] hs⟩ :
        SpecialLinear.sl (Fin 3) ℂ)
      ⟨sl3ExampleE ℂ, by
        have hs : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3 := by simp
        rw [sl3ExampleE_eq_jordanCanonicalMatrix ℂ hs]
        exact jordanCanonicalMatrix_mem_sl ℂ ![3] hs⟩
      ⟨sl3ExampleF ℂ, by
        have hs : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3 := by simp
        rw [sl3ExampleF_eq_jordanSl2F ℂ hs]; exact jordanSl2F_mem_sl ℂ ![3] hs⟩ := by
  have hs : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3 := by simp
  have h := isSl2Triple_jordanSl2 ℂ ![3] hs ⟨0, by decide⟩
  simpa only [← sl3ExampleH_eq_jordanSl2H ℂ hs,
    ← sl3ExampleE_eq_jordanCanonicalMatrix ℂ hs,
    ← sl3ExampleF_eq_jordanSl2F ℂ hs] using h

/-- The explicit `3 × 3` matrices `(sl3ExampleH ℚ, sl3ExampleE ℚ, sl3ExampleF ℚ)` form an
`IsSl2Triple` in `SpecialLinear.sl (Fin 3) ℚ`. -/
theorem sl3Example_isSl2Triple_rat :
    IsSl2Triple
      (⟨sl3ExampleH ℚ, by
        have hs : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3 := by simp
        rw [sl3ExampleH_eq_jordanSl2H ℚ hs]; exact jordanSl2H_mem_sl ℚ ![3] hs⟩ :
        SpecialLinear.sl (Fin 3) ℚ)
      ⟨sl3ExampleE ℚ, by
        have hs : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3 := by simp
        rw [sl3ExampleE_eq_jordanCanonicalMatrix ℚ hs]
        exact jordanCanonicalMatrix_mem_sl ℚ ![3] hs⟩
      ⟨sl3ExampleF ℚ, by
        have hs : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3 := by simp
        rw [sl3ExampleF_eq_jordanSl2F ℚ hs]; exact jordanSl2F_mem_sl ℚ ![3] hs⟩ := by
  have hs : (∑ i : Fin 1, (![3] : Fin 1 → ℕ) i) = 3 := by simp
  have h := isSl2Triple_jordanSl2 ℚ ![3] hs ⟨0, by decide⟩
  simpa only [← sl3ExampleH_eq_jordanSl2H ℚ hs,
    ← sl3ExampleE_eq_jordanCanonicalMatrix ℚ hs,
    ← sl3ExampleF_eq_jordanSl2F ℚ hs] using h

end Sl3Example

end Papers.arxiv_2510_21477
