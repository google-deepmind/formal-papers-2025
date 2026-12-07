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

public import Papers.arxiv_2510_21477.ClassicalSuperalgebras
public import Papers.arxiv_2510_21477.JordanSl2

/-!
# Super Jordan Matrices and Example 4.1 in $\mathfrak{gl}(m|n)$

Formalization of Section 4 (Super Jordan block/matrix definition and Example 4.1) of Junseo Ko,
*Odd nilpotent element and $\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*,
`arXiv:2510.21477v2`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_21477.parityOfSum`,
  `Papers.arxiv_2510_21477.superJordanBlock`,
  `Papers.arxiv_2510_21477.superJordanBlock_eq_upperJordanBlock`,
  `Papers.arxiv_2510_21477.blockDiagonal'_superJordanBlock_eq_jordanNormalMatrix`,
  `Papers.arxiv_2510_21477.IsAlternatingParityBasisPerm`,
  `Papers.arxiv_2510_21477.IsSuperJordanMatrix`,
  `Papers.arxiv_2510_21477.InEvenGLOrbitOfAllOddSuperJordanMatrix`,
  `Papers.arxiv_2510_21477.inEvenGLOrbitOfAllOddSuperJordanMatrix_iff_exists_homogeneousBasis`:
  super Jordan blocks $J_{\lambda, r}^{\mathrm{super}}$, super Jordan matrices with
  alternating-parity homogeneous ordered bases, and $(\mathrm{GL}_m \times \mathrm{GL}_n)$-orbits
  of all-odd-block super Jordan matrices.
- `Papers.arxiv_2510_21477.example41Matrix`,
  `Papers.arxiv_2510_21477.example41BasisPerm`,
  `Papers.arxiv_2510_21477.example41_reindex_eq_blockDiagonal`,
  `Papers.arxiv_2510_21477.example41_isSuperJordanMatrix`: Example 4.1 in $\mathfrak{gl}(4|2)$
  producing $\mathrm{diag}(J_{0, 3}^{\mathrm{super}}, J_{0, 3}^{\mathrm{super}})$.

## Source correspondence

- `main.tex` (Section 4, lines 800–863).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra Matrix
open scoped Finset

section SuperJordanForm

/-- Standard $\mathbb{Z}_2$-parity of a basis index in `Fin m ⊕ Fin n` (`0` on `Fin m`, `1` on
`Fin n`). -/
@[expose] def parityOfSum {m n : ℕ} : Fin m ⊕ Fin n → ZMod 2
  | .inl _ => 0
  | .inr _ => 1

@[simp]
theorem parityOfSum_inl {m n : ℕ} (a : Fin m) : parityOfSum (.inl a : Fin m ⊕ Fin n) = 0 := rfl

@[simp]
theorem parityOfSum_inr {m n : ℕ} (b : Fin n) : parityOfSum (.inr b : Fin m ⊕ Fin n) = 1 := rfl

/-- **Super Jordan block** $J_{\lambda, r}^{\mathrm{super}}$ of eigenvalue `lam` and size `r`
(`main.tex`, Definition lines 808–820), backed by
`Matrix.upperJordanBlock r lam`. -/
public abbrev superJordanBlock (K : Type*) [Semiring K] (lam : K) (r : ℕ) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.upperJordanBlock r lam

/-- Identification of `superJordanBlock K lam r` with `Matrix.upperJordanBlock r lam`. -/
theorem superJordanBlock_eq_upperJordanBlock (K : Type*) [Semiring K] (lam : K) (r : ℕ) :
    superJordanBlock K lam r = Matrix.upperJordanBlock r lam :=
  rfl

/-- Entry evaluation of `superJordanBlock K lam r`. -/
theorem superJordanBlock_apply (K : Type*) [Semiring K] (lam : K) (r : ℕ) (u v : Fin r) :
    superJordanBlock K lam r u v =
      (if u = v then lam else 0) + (if u.1 + 1 = v.1 then 1 else 0) := by
  rw [superJordanBlock_eq_upperJordanBlock, Matrix.upperJordanBlock_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, eq_comm]

/-- At eigenvalue `0`, `superJordanBlock K 0 r` coincides with `jordanBlockMatrix K r`. -/
theorem superJordanBlock_zero (K : Type*) [Semiring K] (r : ℕ) :
    superJordanBlock K 0 r = jordanBlockMatrix K r :=
  rfl

/-- Bridging `Matrix.blockDiagonal' (fun i ↦ superJordanBlock K (lam i) (r i))` to
`Matrix.jordanNormalMatrix r lam hsum` via `finSigmaFinEquiv.trans (finCongr hsum)`. -/
theorem blockDiagonal'_superJordanBlock_eq_jordanNormalMatrix (K : Type*) [Semiring K]
    {b N : ℕ} (lam : Fin b → K) (r : Fin b → ℕ) (hsum : ∑ i, r i = N) :
    Matrix.reindex (finSigmaFinEquiv.trans (finCongr hsum))
        (finSigmaFinEquiv.trans (finCongr hsum))
        (Matrix.blockDiagonal' (fun i ↦ superJordanBlock K (lam i) (r i))) =
      Matrix.jordanNormalMatrix r lam hsum :=
  rfl

/-- A block-indexed permutation `σ : (Σ i : Fin b, Fin (r i)) ≃ Fin m ⊕ Fin n` of the standard
homogeneous basis alternates in parity within every block (`main.tex` lines 804–810). -/
@[expose] def IsAlternatingParityBasisPerm {m n b : ℕ} (r : Fin b → ℕ)
    (σ : (Σ i : Fin b, Fin (r i)) ≃ Fin m ⊕ Fin n) : Prop :=
  ∀ (i : Fin b) (j : ℕ) (hj : j + 1 < r i),
    parityOfSum (σ ⟨i, ⟨j + 1, hj⟩⟩) = parityOfSum (σ ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩) + 1

/-- **Super Jordan matrix** (`main.tex`, Definition lines 808–822):
`M` is a block-diagonal matrix of super Jordan blocks $J_{\lambda_i, r_i}^{\mathrm{super}}$ (`r_i >
0`) with respect to an alternating-parity reordering `σ` of the standard homogeneous basis of
$K^{m|n}$. -/
@[expose] def IsSuperJordanMatrix (K : Type*) [Semiring K] {m n : ℕ}
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K)
    (b : ℕ) (lam : Fin b → K) (r : Fin b → ℕ) : Prop :=
  (∀ i : Fin b, 0 < r i) ∧
    ∃ σ : (Σ i : Fin b, Fin (r i)) ≃ Fin m ⊕ Fin n,
      IsAlternatingParityBasisPerm r σ ∧
        Matrix.reindex σ.symm σ.symm M =
          Matrix.blockDiagonal' (fun i ↦ superJordanBlock K (lam i) (r i))

/-- Predicate that `e ∈ \mathfrak{gl}(m|n)` lies in the $(\mathrm{GL}_m(K) \times
\mathrm{GL}_n(K))$-orbit of a super Jordan matrix composed entirely of super Jordan blocks of odd
size (`main.tex` lines 868–870 and 1467–1474). -/
@[expose] def InEvenGLOrbitOfAllOddSuperJordanMatrix (K : Type*) [CommRing K] {m n : ℕ}
    (e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) : Prop :=
  ∃ (b : ℕ) (lam : Fin b → K) (r : Fin b → ℕ)
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K)
    (g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K),
    IsSuperJordanMatrix K M b lam r ∧ (∀ i : Fin b, Odd (r i)) ∧
      conjByEvenGL K (Fin m) (Fin n) g e = M

private lemma odd_matrix_eq_zero_of_same_parity {K : Type*} [CommRing K] {m n : ℕ}
    {M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (hM : M ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    {x y : Fin m ⊕ Fin n} (hp : parityOfSum x = parityOfSum y) :
    M x y = 0 := by
  have hfb : M.toBlocks₁₁ = 0 ∧ M.toBlocks₂₂ = 0 := by
    rw [← Matrix.fromBlocks_toBlocks M, mem_blockMatrixGrading_fromBlocks_one_iff] at hM
    exact hM
  rcases x with a | a <;> rcases y with b | b
  · exact congrArg (fun A ↦ A a b) hfb.1
  · simp at hp
  · simp at hp
  · exact congrArg (fun D ↦ D a b) hfb.2

private lemma mem_odd_of_diff_parity {K : Type*} [CommRing K] {m n : ℕ}
    {M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (h : ∀ x y : Fin m ⊕ Fin n, parityOfSum x = parityOfSum y → M x y = 0) :
    M ∈ blockMatrixGrading K (Fin m) (Fin n) 1 := by
  rw [← Matrix.fromBlocks_toBlocks M, mem_blockMatrixGrading_fromBlocks_one_iff]
  exact ⟨Matrix.ext fun a b ↦ h (.inl a) (.inl b) rfl,
    Matrix.ext fun a b ↦ h (.inr a) (.inr b) rfl⟩

/-- Any odd matrix `M ∈ \mathfrak{gl}(m|n)_{\bar{1}}` that is a super Jordan matrix necessarily has
all block eigenvalues equal to `0`. -/
theorem eq_zero_of_odd_isSuperJordanMatrix {K : Type*} [CommRing K] {m n b : ℕ}
    {M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K} {lam : Fin b → K} {r : Fin b → ℕ}
    (hM_odd : M ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (hSJ : IsSuperJordanMatrix K M b lam r) :
    ∀ i : Fin b, lam i = 0 := by
  obtain ⟨hr, σ, _, hre⟩ := hSJ
  intro i
  have hent := congrArg (fun A : Matrix _ _ K ↦ A ⟨i, ⟨0, hr i⟩⟩ ⟨i, ⟨0, hr i⟩⟩) hre
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.blockDiagonal'_apply_eq, superJordanBlock_apply] at hent
  rw [odd_matrix_eq_zero_of_same_parity hM_odd rfl] at hent
  simpa using hent.symm

/-- Every eigenvalue-`0` super Jordan matrix is automatically odd (`∈ blockMatrixGrading 1`) and
nilpotent. -/
theorem isSuperJordanMatrix_zero_mem_odd_and_nilpotent {K : Type*} [CommRing K] {m n b : ℕ}
    {M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K} {r : Fin b → ℕ}
    (hSJ : IsSuperJordanMatrix K M b (fun _ ↦ 0) r) :
    M ∈ blockMatrixGrading K (Fin m) (Fin n) 1 ∧ IsNilpotent M := by
  obtain ⟨_, σ, halt, hre⟩ := hSJ
  have hM_eq :
      M = Matrix.reindex σ σ (Matrix.blockDiagonal' fun i ↦ jordanBlockMatrix K (r i)) := by
    have h1 := congrArg (Matrix.reindex σ σ) hre
    simpa [Matrix.reindex_apply] using h1
  refine ⟨mem_odd_of_diff_parity fun x y hp ↦ ?_, ?_⟩
  · rw [hM_eq, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases hxy : (σ.symm x, σ.symm y) with ⟨⟨i, u⟩, ⟨j, v⟩⟩
    have hx : σ.symm x = ⟨i, u⟩ := (Prod.mk.inj hxy).1
    have hy : σ.symm y = ⟨j, v⟩ := (Prod.mk.inj hxy).2
    rw [hx, hy, Matrix.blockDiagonal'_apply]
    dsimp only
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, cast_eq, jordanBlockMatrix_apply]
      split_ifs with huv
      · exfalso
        have hv : v = ⟨u.1 + 1, huv ▸ v.isLt⟩ := Fin.ext huv.symm
        have hstep := halt i u.1 (huv ▸ v.isLt)
        have hux : σ ⟨i, u⟩ = x := by rw [← hx, Equiv.apply_symm_apply]
        have hvy : σ ⟨i, ⟨u.1 + 1, huv ▸ v.isLt⟩⟩ = y := by
          rw [← hv, ← hy, Equiv.apply_symm_apply]
        rw [hux, hvy, hp] at hstep
        have h01 : (0 : ZMod 2) = 1 :=
          add_left_cancel (a := parityOfSum y) (by rw [add_zero]; exact hstep)
        exact absurd h01 (by decide)
      · rfl
    · simp [hij]
  · rw [hM_eq]
    refine ⟨m + n, ?_⟩
    change (Matrix.reindexRingEquiv K σ
      (Matrix.blockDiagonal' fun i ↦ jordanBlockMatrix K (r i))) ^ (m + n) = 0
    rw [← map_pow, ← Matrix.blockDiagonal'_pow]
    have hcard : ∑ i : Fin b, r i = m + n := by
      have hc := Fintype.card_congr σ
      simpa [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin] using hc
    have hpow : (fun i : Fin b ↦ jordanBlockMatrix K (r i)) ^ (m + n) = 0 := funext fun i ↦
      jordanBlockMatrix_pow_eq_zero_of_le K
        (hcard ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (r j)) (Finset.mem_univ i))
    rw [hpow, Matrix.blockDiagonal'_zero, map_zero]

private noncomputable def stdBasisProd (K : Type*) [Semiring K] (m n : ℕ) :
    _root_.Module.Basis (Fin m ⊕ Fin n) K ((Fin m → K) × (Fin n → K)) :=
  (Pi.basisFun K (Fin m ⊕ Fin n)).map (sumFunProdEquiv K (Fin m) (Fin n)).symm

private lemma glMatrixEquivEnd_apply_stdBasisProd {K : Type*} [CommRing K] {m n : ℕ}
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) (x : Fin m ⊕ Fin n) :
    glMatrixEquivEnd K (Fin m) (Fin n) M (stdBasisProd K m n x) =
      (sumFunProdEquiv K (Fin m) (Fin n)).symm (M *ᵥ Pi.single x 1) := by
  rw [glMatrixEquivEnd_apply_apply]
  simp only [stdBasisProd, _root_.Module.Basis.map_apply, Pi.basisFun_apply,
    LinearEquiv.apply_symm_apply]

private lemma stdBasisProd_repr_symm {K : Type*} [CommRing K] {m n : ℕ}
    (u : Fin m ⊕ Fin n → K) (x : Fin m ⊕ Fin n) :
    (stdBasisProd K m n).repr ((sumFunProdEquiv K (Fin m) (Fin n)).symm u) x = u x := by
  simp [stdBasisProd]

private def glFinEquiv (K : Type*) [CommRing K] {k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin k) K) : (Fin k → K) ≃ₗ[K] (Fin k → K) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' g.val) (Matrix.toLin' (g⁻¹ : GL (Fin k) K).val)
    (by rw [← Matrix.toLin'_mul, show g.val * (g⁻¹ : GL (Fin k) K).val = 1 from g.mul_inv,
      Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, show (g⁻¹ : GL (Fin k) K).val * g.val = 1 from g.inv_mul,
      Matrix.toLin'_one])

private lemma glFinEquiv_inv {K : Type*} [CommRing K] {k : ℕ}
    (u : Matrix.GeneralLinearGroup (Fin k) K) (ψ : (Fin k → K) ≃ₗ[K] (Fin k → K))
    (hu : glFinEquiv K u = ψ) : glFinEquiv K u⁻¹ = ψ.symm :=
  hu ▸ rfl

private lemma glMatrixEquivEnd_conjByEvenGL_eq {K : Type*} [CommRing K] {m n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K)
    (e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) :
    glMatrixEquivEnd K (Fin m) (Fin n) (conjByEvenGL K (Fin m) (Fin n) g e) =
      ((glFinEquiv K g.1).prodCongr (glFinEquiv K g.2)).conj
        (glMatrixEquivEnd K (Fin m) (Fin n) e) := by
  let P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K := Matrix.fromBlocks g.1.val 0 0 g.2.val
  let Q : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K :=
    Matrix.fromBlocks (g.1⁻¹ : GL (Fin m) K).val 0 0 (g.2⁻¹ : GL (Fin n) K).val
  have hPQ : P * Q = 1 := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  let Φ := (glFinEquiv K g.1).prodCongr (glFinEquiv K g.2)
  have hPe : ∀ w, (sumFunProdEquiv K (Fin m) (Fin n)).symm
      (P *ᵥ sumFunProdEquiv K (Fin m) (Fin n) w) = Φ w := fun ⟨u, w⟩ ↦ by
    ext a <;> simp [P, Φ, glFinEquiv, Matrix.fromBlocks_mulVec]
  have hQe : ∀ w, (sumFunProdEquiv K (Fin m) (Fin n)).symm
      (Q *ᵥ sumFunProdEquiv K (Fin m) (Fin n) w) = Φ.symm w := fun ⟨u, w⟩ ↦ by
    ext a <;> simp [Q, Φ, glFinEquiv, Matrix.fromBlocks_mulVec]
  refine LinearMap.ext fun w ↦ ?_
  rw [conjByEvenGL_apply, glMatrixEquivEnd_apply_apply, LinearEquiv.conj_apply_apply,
    glMatrixEquivEnd_apply_apply]
  change (sumFunProdEquiv K (Fin m) (Fin n)).symm
    ((P * e * P⁻¹) *ᵥ sumFunProdEquiv K (Fin m) (Fin n) w) = _
  rw [Matrix.inv_eq_right_inv hPQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← hPe, ← hQe, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private lemma sum_subtype_eq_of_eq_zero {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (P : ι → Prop) [DecidablePred P] (g : ι → M) (hg : ∀ x, ¬ P x → g x = 0) :
    (∑ x, g x) = ∑ x : {x : ι // P x}, g x.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P,
    Finset.sum_eq_zero fun x hx ↦ hg x (Finset.mem_filter.mp hx).2, add_zero,
    ← Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp)]

private lemma toMatrix_reindex_eq {K M ι ι' : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (v : _root_.Module.Basis ι K M) (τ : ι ≃ ι') (T : M →ₗ[K] M) :
    LinearMap.toMatrix (v.reindex τ) (v.reindex τ) T =
      (LinearMap.toMatrix v v T).reindex τ τ := by
  ext a b; simp [LinearMap.toMatrix_apply]

private noncomputable def glOfBasis (K : Type*) [Field K] {k : ℕ}
    (c : _root_.Module.Basis (Fin k) K (Fin k → K)) : Matrix.GeneralLinearGroup (Fin k) K :=
  let Φ := (Pi.basisFun K (Fin k)).equiv c (Equiv.refl _)
  ⟨LinearMap.toMatrix' Φ.toLinearMap, LinearMap.toMatrix' Φ.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, Φ.symm_trans_self]; simp,
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, Φ.self_trans_symm]; simp⟩

private lemma glFinEquiv_glOfBasis (K : Type*) [Field K] {k : ℕ}
    (c : _root_.Module.Basis (Fin k) K (Fin k → K)) :
    glFinEquiv K (glOfBasis K c) = (Pi.basisFun K (Fin k)).equiv c (Equiv.refl _) :=
  LinearEquiv.ext fun u ↦ by
    change Matrix.toLin' (LinearMap.toMatrix' _) u = _
    rw [Matrix.toLin'_toMatrix']; rfl

/-- Coordinate-free homogeneous-basis characterization of the
$(\mathrm{GL}_m(K) \times \mathrm{GL}_n(K))$-orbit of an all-odd-block super Jordan matrix
(`main.tex`, lines 808–822): an odd matrix
`e ∈ \mathfrak{gl}(m|n)_{\bar{1}}` lies in the $(\mathrm{GL}_m(K) \times
\mathrm{GL}_n(K))$-orbit of an all-odd-block super Jordan matrix if and only if `K^{m|n}`
admits a homogeneous basis `v` partitioned into odd-length chains with alternating parities
along each chain such that the matrix of `e` in `v` is `Matrix.jordanNormalMatrix r 0 hsum`. -/
theorem inEvenGLOrbitOfAllOddSuperJordanMatrix_iff_exists_homogeneousBasis
    (K : Type*) [Field K] {m n : ℕ}
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (he_odd : e ∈ blockMatrixGrading K (Fin m) (Fin n) 1) :
    InEvenGLOrbitOfAllOddSuperJordanMatrix K e ↔
      ∃ (b : ℕ) (r : Fin b → ℕ) (_ : ∀ i : Fin b, Odd (r i))
        (hsum : ∑ i : Fin b, r i = m + n)
        (p : (Σ i : Fin b, Fin (r i)) → ZMod 2),
        (∀ (i : Fin b) (u : Fin (r i)) (hu : u.1 + 1 < r i),
          p ⟨i, ⟨u.1 + 1, hu⟩⟩ = p ⟨i, u⟩ + 1) ∧
        ∃ v : _root_.Module.Basis (Σ i : Fin b, Fin (r i)) K
            ((Fin m → K) × (Fin n → K)),
          (∀ x, v x ∈ prodGrading K (Fin m → K) (Fin n → K) (p x)) ∧
          LinearMap.toMatrix (v.reindex (finSigmaFinEquiv.trans (finCongr hsum)))
            (v.reindex (finSigmaFinEquiv.trans (finCongr hsum)))
            (glMatrixEquivEnd K (Fin m) (Fin n) e) =
            Matrix.jordanNormalMatrix r (fun _ ↦ 0) hsum := by
  constructor
  · rintro ⟨b, lam, r, M, g, hSJ, hodd, hg⟩
    have hM_odd : M ∈ blockMatrixGrading K (Fin m) (Fin n) 1 :=
      hg ▸ (conjByEvenGL K (Fin m) (Fin n) g).map_mem he_odd
    obtain rfl : lam = fun _ ↦ 0 := funext (eq_zero_of_odd_isSuperJordanMatrix hM_odd hSJ)
    obtain ⟨_, σ, halt, hre⟩ := hSJ
    have hsum : ∑ i : Fin b, r i = m + n := by
      simpa [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr σ
    let Φ := (glFinEquiv K g.1).prodCongr (glFinEquiv K g.2)
    let v : _root_.Module.Basis (Σ i : Fin b, Fin (r i)) K ((Fin m → K) × (Fin n → K)) :=
      ((stdBasisProd K m n).reindex σ.symm).map Φ.symm
    refine ⟨b, r, hodd, hsum, fun x ↦ parityOfSum (σ x), fun i u hu ↦ halt i u.1 hu, v,
      fun x ↦ ?_, ?_⟩
    · simp only [v, _root_.Module.Basis.map_apply, _root_.Module.Basis.reindex_apply,
        Equiv.symm_symm]
      rcases hσx : σ x with a | c
      · rw [show stdBasisProd K m n (.inl a) = (Pi.single a 1, 0) from
          by ext w <;> simp [stdBasisProd, Pi.single_apply]]
        simp [Φ]
      · rw [show stdBasisProd K m n (.inr c) = (0, Pi.single c 1) from
          by ext w <;> simp [stdBasisProd, Pi.single_apply]]
        simp [Φ]
    · rw [toMatrix_reindex_eq, ← blockDiagonal'_superJordanBlock_eq_jordanNormalMatrix]
      congr 1; ext x y; rw [LinearMap.toMatrix_apply]
      have hconj := hg ▸ glMatrixEquivEnd_conjByEvenGL_eq g e
      have hinter : glMatrixEquivEnd K (Fin m) (Fin n) e (Φ.symm (stdBasisProd K m n (σ y))) =
          Φ.symm (glMatrixEquivEnd K (Fin m) (Fin n) M (stdBasisProd K m n (σ y))) := by
        have h1 := LinearMap.congr_fun hconj (stdBasisProd K m n (σ y))
        rw [LinearEquiv.conj_apply_apply] at h1
        exact (Φ.symm_apply_eq.mpr h1).symm
      rw [show v y = Φ.symm (stdBasisProd K m n (σ y)) by simp [v], hinter]
      simp only [v, _root_.Module.Basis.map_repr, _root_.Module.Basis.repr_reindex_apply,
        LinearEquiv.trans_apply, LinearEquiv.symm_symm, Equiv.symm_symm,
        LinearEquiv.apply_symm_apply, glMatrixEquivEnd_apply_stdBasisProd,
        stdBasisProd_repr_symm, Matrix.mulVec_single_one, Matrix.col_apply]
      exact congrArg (fun A : Matrix _ _ K ↦ A x y) hre
  · rintro ⟨b, r, hodd, hsum, p, hp, v, hv, hmat⟩
    have hr_pos : ∀ i : Fin b, 0 < r i := fun i ↦ by rcases hodd i with ⟨k, hk⟩; omega
    let I₀ := {x : Σ i : Fin b, Fin (r i) // p x = 0}
    let I₁ := {x : Σ i : Fin b, Fin (r i) // p x = 1}
    have hv₀ : ∀ x : I₀, (v x.1).2 = 0 := fun x ↦
      (mem_prodGrading_zero_iff K _ _).mp (by simpa [x.2] using hv x.1)
    have hv₁ : ∀ x : I₁, (v x.1).1 = 0 := fun x ↦
      (mem_prodGrading_one_iff K _ _).mp (by simpa [x.2] using hv x.1)
    let f₀ : I₀ → (Fin m → K) := fun x ↦ (v x.1).1
    let f₁ : I₁ → (Fin n → K) := fun x ↦ (v x.1).2
    have hli₀ : LinearIndependent K f₀ := Fintype.linearIndependent_iff.mpr fun c hc x₀ ↦ by
      have h0 : (∑ x, (if h : p x = 0 then c ⟨x, h⟩ else 0) • v x) = 0 := Prod.ext
        (by simp only [Prod.fst_sum, Prod.smul_fst]
            rw [sum_subtype_eq_of_eq_zero (fun x ↦ p x = 0) _ (fun x hx ↦ by simp [hx])]
            refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hc
            simp [x.2, f₀])
        (by simp only [Prod.snd_sum, Prod.smul_snd]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            by_cases hx : p x = 0
            · simp [hx, hv₀ ⟨x, hx⟩]
            · simp [hx])
      simpa [x₀.2] using Fintype.linearIndependent_iff.mp v.linearIndependent _ h0 x₀.1
    have hsp₀ : ⊤ ≤ Submodule.span K (Set.range f₀) := fun u _ ↦ by
      have hu : u = ∑ x, v.repr (u, (0 : Fin n → K)) x • (v x).1 := by
        simpa only [Prod.fst_sum, Prod.smul_fst] using
          congrArg Prod.fst (v.sum_repr (u, (0 : Fin n → K))).symm
      rw [hu, sum_subtype_eq_of_eq_zero (fun x ↦ p x = 0) _ fun x hx ↦ by
        rcases eq_zero_or_eq_one (p x) with h0 | h1
        · exact absurd h0 hx
        · rw [hv₁ ⟨x, h1⟩, smul_zero]]
      exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    have hli₁ : LinearIndependent K f₁ := Fintype.linearIndependent_iff.mpr fun c hc x₁ ↦ by
      have h0 : (∑ x, (if h : p x = 1 then c ⟨x, h⟩ else 0) • v x) = 0 := Prod.ext
        (by simp only [Prod.fst_sum, Prod.smul_fst]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            by_cases hx : p x = 1
            · simp [hx, hv₁ ⟨x, hx⟩]
            · simp [hx])
        (by simp only [Prod.snd_sum, Prod.smul_snd]
            rw [sum_subtype_eq_of_eq_zero (fun x ↦ p x = 1) _ (fun x hx ↦ by simp [hx])]
            refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hc
            simp [x.2, f₁])
      simpa [x₁.2] using Fintype.linearIndependent_iff.mp v.linearIndependent _ h0 x₁.1
    have hsp₁ : ⊤ ≤ Submodule.span K (Set.range f₁) := fun w _ ↦ by
      have hw : w = ∑ x, v.repr ((0 : Fin m → K), w) x • (v x).2 := by
        simpa only [Prod.snd_sum, Prod.smul_snd] using
          congrArg Prod.snd (v.sum_repr ((0 : Fin m → K), w)).symm
      rw [hw, sum_subtype_eq_of_eq_zero (fun x ↦ p x = 1) _ fun x hx ↦ by
        rcases eq_zero_or_eq_one (p x) with h0 | h1
        · rw [hv₀ ⟨x, h0⟩, smul_zero]
        · exact absurd h1 hx]
      exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    let b₀ : _root_.Module.Basis I₀ K (Fin m → K) := _root_.Module.Basis.mk hli₀ hsp₀
    let b₁ : _root_.Module.Basis I₁ K (Fin n → K) := _root_.Module.Basis.mk hli₁ hsp₁
    let e₀ : I₀ ≃ Fin m := Fintype.equivOfCardEq (by
      rw [← _root_.Module.finrank_eq_card_basis b₀, _root_.Module.finrank_fin_fun,
        Fintype.card_fin])
    let e₁ : I₁ ≃ Fin n := Fintype.equivOfCardEq (by
      rw [← _root_.Module.finrank_eq_card_basis b₁, _root_.Module.finrank_fin_fun,
        Fintype.card_fin])
    let eCompl : {x : Σ i : Fin b, Fin (r i) // ¬ p x = 0} ≃ I₁ :=
      Equiv.subtypeEquivRight fun x ↦ by rcases eq_zero_or_eq_one (p x) with h | h <;> simp [h]
    let σ : (Σ i : Fin b, Fin (r i)) ≃ Fin m ⊕ Fin n :=
      (Equiv.sumCompl (fun x ↦ p x = 0)).symm.trans (e₀.sumCongr (eCompl.trans e₁))
    have hpar : ∀ x : Σ i : Fin b, Fin (r i), parityOfSum (σ x) = p x := fun x ↦ by
      rcases eq_zero_or_eq_one (p x) with h | h <;> simp [σ, h]
    have halt : IsAlternatingParityBasisPerm r σ := fun i j hj ↦ by
      rw [hpar, hpar]; exact hp i ⟨j, Nat.lt_of_succ_lt hj⟩ hj
    let c₀ := b₀.reindex e₀
    let c₁ := b₁.reindex e₁
    let Φ₁ := (Pi.basisFun K (Fin m)).equiv c₀ (Equiv.refl _)
    let Φ₂ := (Pi.basisFun K (Fin n)).equiv c₁ (Equiv.refl _)
    let g₁ := glOfBasis K c₀
    let g₂ := glOfBasis K c₁
    let Φ := Φ₁.prodCongr Φ₂
    have hΦ_std : ∀ x : Σ i : Fin b, Fin (r i), Φ (stdBasisProd K m n (σ x)) = v x := fun x ↦ by
      rcases eq_zero_or_eq_one (p x) with hx | hx
      · rw [show σ x = .inl (e₀ ⟨x, hx⟩) by simp [σ, hx],
          show stdBasisProd K m n (.inl (e₀ ⟨x, hx⟩)) = (Pi.single (e₀ ⟨x, hx⟩) 1, 0) from
            by ext w <;> simp [stdBasisProd, Pi.single_apply]]
        refine Prod.ext ?_ ?_
        · dsimp only [Φ, LinearEquiv.prodCongr_apply, Prod.map_apply, Φ₁]
          rw [← Pi.basisFun_apply, _root_.Module.Basis.equiv_apply]
          simp [c₀, b₀, f₀]
        · dsimp only [Φ, LinearEquiv.prodCongr_apply, Prod.map_apply]
          rw [map_zero, hv₀ ⟨x, hx⟩]
      · have hne : p x ≠ 0 := by rw [hx]; decide
        rw [show σ x = .inr (e₁ ⟨x, hx⟩) by simp [σ, hne, eCompl]; rfl,
          show stdBasisProd K m n (.inr (e₁ ⟨x, hx⟩)) = (0, Pi.single (e₁ ⟨x, hx⟩) 1) from
            by ext w <;> simp [stdBasisProd, Pi.single_apply]]
        refine Prod.ext ?_ ?_
        · dsimp only [Φ, LinearEquiv.prodCongr_apply, Prod.map_apply]
          rw [map_zero, hv₁ ⟨x, hx⟩]
        · dsimp only [Φ, LinearEquiv.prodCongr_apply, Prod.map_apply, Φ₂]
          rw [← Pi.basisFun_apply, _root_.Module.Basis.equiv_apply]
          simp [c₁, b₁, f₁]
    let g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K :=
      (g₁⁻¹, g₂⁻¹)
    let M := conjByEvenGL K (Fin m) (Fin n) g e
    refine ⟨b, fun _ ↦ 0, r, M, g, ⟨hr_pos, σ, halt, ?_⟩, hodd, rfl⟩
    let τ := finSigmaFinEquiv.trans (finCongr hsum)
    rw [toMatrix_reindex_eq, ← blockDiagonal'_superJordanBlock_eq_jordanNormalMatrix] at hmat
    have hmat_blk : LinearMap.toMatrix v v (glMatrixEquivEnd K (Fin m) (Fin n) e) =
        Matrix.blockDiagonal' (fun i ↦ superJordanBlock K 0 (r i)) := by
      ext a b
      simpa [Matrix.reindex_apply, τ] using congrArg (fun A : Matrix _ _ K ↦ A (τ a) (τ b)) hmat
    rw [← hmat_blk]
    have hconj : glMatrixEquivEnd K (Fin m) (Fin n) M =
        Φ.symm.conj (glMatrixEquivEnd K (Fin m) (Fin n) e) := by
      dsimp only [M]
      rw [glMatrixEquivEnd_conjByEvenGL_eq g e]
      change ((glFinEquiv K g₁⁻¹).prodCongr (glFinEquiv K g₂⁻¹)).conj _ = _
      rw [glFinEquiv_inv g₁ Φ₁ (glFinEquiv_glOfBasis K c₀),
        glFinEquiv_inv g₂ Φ₂ (glFinEquiv_glOfBasis K c₁)]
      rfl
    ext x y
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, LinearMap.toMatrix_apply]
    have hMxy : M (σ x) (σ y) =
        (stdBasisProd K m n).repr
          (glMatrixEquivEnd K (Fin m) (Fin n) M (stdBasisProd K m n (σ y))) (σ x) := by
      rw [glMatrixEquivEnd_apply_stdBasisProd, stdBasisProd_repr_symm,
        Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hMxy, hconj, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, hΦ_std y]
    have hveq : ((stdBasisProd K m n).reindex σ.symm).map Φ = v :=
      _root_.Module.Basis.eq_of_apply_eq fun z ↦ by simp [hΦ_std z]
    rw [← hveq]
    simp [_root_.Module.Basis.map_repr]

end SuperJordanForm

section Example4_1

/-- Explicit odd nilpotent matrix $x \in \mathfrak{gl}(4|2)$ of Example 4.1
(`main.tex`, lines 824–837). -/
@[expose] def example41Matrix (K : Type*) [Semiring K] : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) K :=
  Matrix.of fun u v ↦ match u, v with
    | .inl 0, .inr 0 => 1
    | .inl 1, .inr 1 => 1
    | .inr 0, .inl 2 => 1
    | .inr 1, .inl 3 => 1
    | _, _ => 0

/-- Entry evaluation of `example41Matrix K`. -/
@[simp]
theorem example41Matrix_apply (K : Type*) [Semiring K] (u v : Fin 4 ⊕ Fin 2) :
    example41Matrix K u v = match u, v with
      | .inl 0, .inr 0 => 1
      | .inl 1, .inr 1 => 1
      | .inr 0, .inl 2 => 1
      | .inr 1, .inl 3 => 1
      | _, _ => 0 :=
  rfl

/-- Alternating-parity ordered basis `{e_{\bar{2}}, e_2, e_{\bar{4}}} ⊔ {e_{\bar{1}}, e_1,
e_{\bar{3}}}` of Example 4.1 (`main.tex` line 840). -/
@[expose] def example41BasisPerm : (Σ _ : Fin 2, Fin 3) ≃ Fin 4 ⊕ Fin 2 where
  toFun
    | ⟨0, 0⟩ => .inl 1
    | ⟨0, 1⟩ => .inr 1
    | ⟨0, 2⟩ => .inl 3
    | ⟨1, 0⟩ => .inl 0
    | ⟨1, 1⟩ => .inr 0
    | ⟨1, 2⟩ => .inl 2
  invFun
    | .inl 0 => ⟨1, 0⟩
    | .inl 1 => ⟨0, 0⟩
    | .inl 2 => ⟨1, 2⟩
    | .inl 3 => ⟨0, 2⟩
    | .inr 0 => ⟨1, 1⟩
    | .inr 1 => ⟨0, 1⟩
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv x := by rcases x with a | a <;> fin_cases a <;> rfl

/-- **Example 4.1** (`main.tex`, lines 824–863):
reindexing `example41Matrix K` by `example41BasisPerm` produces
$\mathrm{diag}(J_{0, 3}^{\mathrm{super}}, J_{0, 3}^{\mathrm{super}})$. -/
theorem example41_reindex_eq_blockDiagonal (K : Type*) [Semiring K] :
    Matrix.reindex example41BasisPerm.symm example41BasisPerm.symm (example41Matrix K) =
      Matrix.blockDiagonal' (fun _ : Fin 2 ↦ superJordanBlock K 0 3) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  fin_cases i <;> fin_cases u <;> fin_cases j <;> fin_cases v <;>
    simp [example41BasisPerm, Matrix.blockDiagonal'_apply, TauCeti.superdiagonalShift_apply]

/-- `example41Matrix K` is a super Jordan matrix with two blocks of odd size `3` and eigenvalue
`0`. -/
theorem example41_isSuperJordanMatrix (K : Type*) [Semiring K] :
    IsSuperJordanMatrix K (example41Matrix K) 2 ![0, 0] ![3, 3] := by
  have h0 : (![0, 0] : Fin 2 → K) = fun _ ↦ 0 := funext fun i ↦ by fin_cases i <;> rfl
  have h3 : (![3, 3] : Fin 2 → ℕ) = fun _ ↦ 3 := funext fun i ↦ by fin_cases i <;> rfl
  rw [h0, h3]
  refine ⟨fun _ ↦ Nat.succ_pos 2, example41BasisPerm, ?_, example41_reindex_eq_blockDiagonal K⟩
  intro i j hj
  dsimp only at hj
  have hj2 : j < 2 := by omega
  fin_cases i <;> interval_cases j <;> decide +revert

end Example4_1

end Papers.arxiv_2510_21477
