module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bich Van Nguyen, Nguyen Cao Manh Thang,
   "Representation Theory of $UT_3(\mathbb{F}_3)$ and its Applications to Equivariant
   Decomposition in Neural Architectures", arXiv:2507.08397, https://arxiv.org/abs/2507.08397.
   Original paper copyright (c) 2025 Bich Van Nguyen and Nguyen Cao Manh Thang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08397.FeatureSpaceDecomposition

/-!
# Equivariant Filter Partition and Parameter-Space Dimension

This module formalizes the equivariant filter partition theorem, its self-representation and
multiplicity-one remarks, and the equivariant filter parameter count from Section 3.1
(`Paper-AMC2025-nbvan-v6.tex`, lines 473–558) of Bich Van Nguyen and Nguyen Cao Manh Thang,
*"Representation Theory of $UT_3(\mathbb{F}_3)$ and its Applications to Equivariant Decomposition
in Neural Architectures"* (`arXiv:2507.08397v1`).

By Schur's lemma, every equivariant operator-valued filter $\psi : G \to \mathrm{Hom}_G(V, W)$
between finite-dimensional complex representations simultaneously conjugates via $\psi$- and
$g$-independent change-of-basis matrices $Q_{\mathrm{in}}, Q_{\mathrm{out}}$ into a block matrix
whose off-diagonal isotypic blocks vanish ($\kappa_{j i}(g) = 0$ for $j \neq i$) and whose
diagonal isotypic blocks are Kronecker products $\kappa_{i i}(g) = A^{(i)}(g) \otimes I_{d_i}$,
reducing the complex filter parameter dimension from $|G| (\dim V)(\dim W)$ to
$|G| \sum_i m_i n_i$.

## Main declarations

* `directSumPowBasis`, `directSumPowBasis_def`, `directSumPowBasis_repr_apply`: canonical
  coordinate basis of `∀ i : ι, Fin (m i) → Fin (d i) → k` indexed by
  `Σ i : ι, Fin (m i) × Fin (d i)`.
* `intertwiningMapDirectSumPowEquivMatrix`,
  `intertwiningMapDirectSumPowEquivMatrix_symm_apply`,
  `apply_eq_sum_intertwiningMapDirectSumPowEquivMatrix`,
  `toMatrix_intertwiningMapDirectSumPow_of_ne`,
  `toMatrix_intertwiningMapDirectSumPow_diag`: $k$-linear equivalence identifying intertwiners
  between multiplicity powers of pairwise inequivalent coordinate irreducibles with families of
  multiplicity matrices `∀ i, Matrix (Fin (n i)) (Fin (m i)) k`, and its Kronecker matrix-block
  characterization $A^{(i)} \otimes I_{d_i}$.
* `exists_invertible_matrices_kronecker_filter_partition`: simultaneous basis change
  $Q_{\mathrm{out}}^{-1} \psi(g) Q_{\mathrm{in}}$ partitioning every complex equivariant filter
  into zero off-diagonal blocks and Kronecker diagonal blocks $A^{(i)}(g) \otimes I_{d_i}$ with
  uniquely determined matrices $A^{(i)}(g)$.
* `exists_invertible_matrix_self_kronecker_filter_partition` and `kronecker_fin_one_eq_smul_one`:
  single-matrix block-diagonal specialization when $V = W$ and scalar-matrix specialization when
  $m_i = n_i = 1$.
* `equivariantFilterSubmodule`, `equivariantFilterSubmodule_def`,
  `mem_equivariantFilterSubmodule_iff`, `equivariantFilterSubmoduleEquivFunIntertwiningMap`,
  `equivariantFilterSubmoduleEquivFunIntertwiningMap_def`,
  `equivariantFilterSubmoduleEquivFunIntertwiningMap_apply`,
  `equivariantFilterSubmoduleEquivFunIntertwiningMap_symm_apply`,
  `finrank_equivariantFilterSubmodule_complex`, and `finrank_unconstrainedFilterSpace_complex`:
  submodule of equivariant filters, its identification with `G → IntertwiningMap ρ_V ρ_W`, and
  the exact complex dimension reduction from $|G| (\sum_i m_i d_i)(\sum_j n_j d_j)$ to
  $|G| \sum_i m_i n_i$.

## Source correspondence

* **§3.1 (`Paper-AMC2025-nbvan-v6.tex`, lines 473–558)**:
  * Equivariant filter partition (Theorem 3.2, eqs. `(3.2)`–`(3.7)`,
    lines 473–534): `directSumPowBasis`, `intertwiningMapDirectSumPowEquivMatrix`,
    `toMatrix_intertwiningMapDirectSumPow_of_ne`, `toMatrix_intertwiningMapDirectSumPow_diag`,
    `exists_invertible_matrices_kronecker_filter_partition`.
  * Self-representation and multiplicity-one specializations (Remark 3.3, eq. `(3.8)`,
    lines 535–543): `exists_invertible_matrix_self_kronecker_filter_partition`,
    `kronecker_fin_one_eq_smul_one`.
  * Filter parameter-space dimension count (line 551): `equivariantFilterSubmodule`,
    `equivariantFilterSubmoduleEquivFunIntertwiningMap`,
    `finrank_equivariantFilterSubmodule_complex`, `finrank_unconstrainedFilterSpace_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_08397

open Matrix Representation

/-! ### 1. Canonical Basis for Multiplicity Powers of Coordinate Spaces -/

section StandardBasis

/-- Canonical coordinate basis of the multiplicity-power space `∀ i : ι, Fin (m i) → Fin (d i) → k`
indexed by `Σ i : ι, Fin (m i) × Fin (d i)`. -/
@[nolint defsWithUnderscore]
noncomputable def directSumPowBasis (k : Type*) [Semiring k] {ι : Type*} [Fintype ι]
    (m d : ι → ℕ) :
    Module.Basis (Σ i : ι, Fin (m i) × Fin (d i)) k (∀ i : ι, Fin (m i) → Fin (d i) → k) :=
  Pi.basis fun i ↦
    (Pi.basis fun _ : Fin (m i) ↦ Pi.basisFun k (Fin (d i))).reindex
      (Equiv.sigmaEquivProd (Fin (m i)) (Fin (d i)))

/-- Defining formula for `directSumPowBasis`. -/
theorem directSumPowBasis_def (k : Type*) [Semiring k] {ι : Type*} [Fintype ι]
    (m d : ι → ℕ) :
    directSumPowBasis k m d = Pi.basis fun i ↦
      (Pi.basis fun _ : Fin (m i) ↦ Pi.basisFun k (Fin (d i))).reindex
        (Equiv.sigmaEquivProd (Fin (m i)) (Fin (d i))) := (rfl)

@[simp, grind =]
theorem directSumPowBasis_repr_apply {k : Type*} [Semiring k] {ι : Type*} [Fintype ι]
    (m d : ι → ℕ)
    (x : ∀ i : ι, Fin (m i) → Fin (d i) → k) (i : ι) (l : Fin (m i)) (q : Fin (d i)) :
    (directSumPowBasis k m d).repr x ⟨i, (l, q)⟩ = x i l q := by
  simp [directSumPowBasis_def]

private theorem directSumPowBasis_apply {k : Type*} [Semiring k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m d : ι → ℕ) (i : ι) (l : Fin (m i)) (q : Fin (d i)) :
    directSumPowBasis k m d ⟨i, (l, q)⟩ =
      Pi.single i (Pi.single l (Pi.single q (1 : k))) := by
  ext i' l' q'
  rw [directSumPowBasis_def, Pi.basis_apply]
  by_cases hi : i' = i
  · subst hi
    simp
  · simp [hi]

end StandardBasis

/-! ### 2. Schur Block Decomposition of Intertwiners Between Multiplicity Powers -/

section IntertwinerMatrixEquiv

/-- Equivariant coordinate inclusion of the `(i, l)`-th copy of `μ i` into `directSumPow μ m`. -/
@[nolint defsWithUnderscore]
noncomputable def directSumPowSingle {k G ι : Type*} [Semiring k] [Monoid G]
    [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (μ : ∀ i, Representation k G (V i)) (m : ι → ℕ) (i : ι) (l : Fin (m i)) :
    IntertwiningMap (μ i) (directSumPow μ m) where
  toLinearMap :=
    LinearMap.single k (fun i' ↦ Fin (m i') → V i') i ∘ₗ
      LinearMap.single k (fun _ : Fin (m i) ↦ V i) l
  isIntertwining' g := LinearMap.ext fun v ↦ funext fun i' ↦ funext fun l' ↦ by
    simp only [LinearMap.comp_apply, LinearMap.coe_single, directSumPow_apply]
    by_cases hi : i' = i
    · subst hi
      by_cases hl : l' = l
      · subst hl
        simp
      · simp [hl]
    · simp [hi]

/-- Equivariant coordinate projection from `directSumPow μ n` onto the `(j, r)`-th copy of
`μ j`. -/
@[nolint defsWithUnderscore]
def directSumPowProj {k G ι : Type*} [Semiring k] [Monoid G]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (μ : ∀ i, Representation k G (V i)) (n : ι → ℕ) (j : ι) (r : Fin (n j)) :
    IntertwiningMap (directSumPow μ n) (μ j) where
  toLinearMap := LinearMap.proj r ∘ₗ LinearMap.proj j
  isIntertwining' g := LinearMap.ext fun y ↦ by
    simp [directSumPow_apply]

/-- Distinguished `0`-th coordinate index of an irreducible coordinate representation
`μ : Representation k G (Fin d → k)`, using `0 < d`. -/
@[nolint defsWithUnderscore]
def irrepZeroIdx {k G : Type*} [Field k] [Group G] {d : ℕ}
    (μ : Representation k G (Fin d → k)) [μ.IsIrreducible] : Fin d :=
  ⟨0, by simpa using (inferInstance : μ.IsIrreducible).finrank_pos⟩

/-- **Schur block decomposition of intertwiners between multiplicity powers**: over an algebraically
closed field `k`, the space of intertwining maps between `directSumPow μ m` and `directSumPow μ n`
for a finite family `μ` of pairwise non-equivalent irreducible coordinate representations is
`k`-linearly isomorphic to the product of multiplicity-matrix spaces
`∀ i : ι, Matrix (Fin (n i)) (Fin (m i)) k`. -/
@[nolint defsWithUnderscore]
noncomputable def intertwiningMapDirectSumPowEquivMatrix
    {k G ι : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite ι] {d : ι → ℕ}
    (μ : ∀ i, Representation k G (Fin (d i) → k)) [∀ i, (μ i).IsIrreducible]
    (hpair : Pairwise fun i j ↦ IsEmpty ((μ i).Equiv (μ j))) (m n : ι → ℕ) :
    Representation.IntertwiningMap (directSumPow μ m) (directSumPow μ n) ≃ₗ[k]
      (∀ i : ι, Matrix (Fin (n i)) (Fin (m i)) k) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let z : ∀ i : ι, Fin (d i) := fun i ↦ irrepZeroIdx (μ i)
  let extract : IntertwiningMap (directSumPow μ m) (directSumPow μ n) →
      ∀ i : ι, Matrix (Fin (n i)) (Fin (m i)) k :=
    fun T i r l ↦ T (Pi.single i (Pi.single l (Pi.single (z i) 1))) i r (z i)
  let buildLin : (∀ i : ι, Matrix (Fin (n i)) (Fin (m i)) k) →
      (∀ i : ι, Fin (m i) → Fin (d i) → k) →ₗ[k] (∀ j : ι, Fin (n j) → Fin (d j) → k) :=
    fun A ↦
      { toFun x j r := ∑ l : Fin (m j), A j r l • x j l
        map_add' x₁ x₂ := by
          ext j r q
          simp [smul_add, Finset.sum_add_distrib]
        map_smul' c x := by
          ext j r q
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring }
  let build : (∀ i : ι, Matrix (Fin (n i)) (Fin (m i)) k) →
      IntertwiningMap (directSumPow μ m) (directSumPow μ n) :=
    fun A ↦
      { toLinearMap := buildLin A
        isIntertwining' g := LinearMap.ext fun x ↦ funext fun j ↦ funext fun r ↦ by
          change (∑ l : Fin (m j), A j r l • directSumPow μ m g x j l) =
            directSumPow μ n g (buildLin A x) j r
          rw [directSumPow_apply]
          change (∑ l : Fin (m j), A j r l • directSumPow μ m g x j l) =
            μ j g (∑ l : Fin (m j), A j r l • x j l)
          rw [map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [directSumPow_apply, map_smul] }
  have h_off : ∀ (T : IntertwiningMap (directSumPow μ m) (directSumPow μ n))
      {j i : ι}, j ≠ i → ∀ (r : Fin (n j)) (l : Fin (m i)) (v : Fin (d i) → k),
      T (Pi.single i (Pi.single l v)) j r = 0 := by
    intro T j i hij r l v
    let compMap : IntertwiningMap (μ i) (μ j) :=
      (directSumPowProj μ n j r).comp (T.comp (directSumPowSingle μ m i l))
    have hzero : compMap = 0 := intertwiningMap_eq_zero_of_isEmpty_equiv (hpair hij.symm) compMap
    exact congrArg (fun f : IntertwiningMap (μ i) (μ j) ↦ f v) hzero
  have h_diag : ∀ (T : IntertwiningMap (directSumPow μ m) (directSumPow μ n))
      (i : ι) (r : Fin (n i)) (l : Fin (m i)) (v : Fin (d i) → k),
      T (Pi.single i (Pi.single l v)) i r = extract T i r l • v := by
    intro T i r l v
    let compMap : IntertwiningMap (μ i) (μ i) :=
      (directSumPowProj μ n i r).comp (T.comp (directSumPowSingle μ m i l))
    obtain ⟨c, hc⟩ := exists_eq_smul_id_of_isIrreducible compMap
    have hc_val : extract T i r l = c := by
      have h1 := congrFun (LinearMap.congr_fun hc (Pi.single (z i) 1)) (z i)
      simpa [compMap, extract, directSumPowProj, directSumPowSingle] using h1
    rw [hc_val]
    have h2 := LinearMap.congr_fun hc v
    simpa [compMap, directSumPowProj, directSumPowSingle] using h2
  have h_decomp : ∀ x : ∀ i : ι, Fin (m i) → Fin (d i) → k,
      x = ∑ i : ι, ∑ l : Fin (m i), Pi.single i (Pi.single l (x i l)) := by
    intro x
    ext i₀ l₀ q₀
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single l₀]
      · simp
      · intro l _ hl
        simp [hl.symm]
      · intro hl₀
        exact absurd (Finset.mem_univ l₀) hl₀
    · intro i _ hi
      have h0 : ∀ l : Fin (m i),
          (Pi.single i (Pi.single l (x i l)) : ∀ i', Fin (m i') → Fin (d i') → k) i₀ l₀ q₀ = 0 :=
        fun l ↦ by simp [hi.symm]
      simp [h0]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀
  refine
    { toFun := extract
      invFun := build
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv T := IntertwiningMap.ext <| LinearMap.ext fun x ↦ funext fun j ↦ funext fun r ↦
        funext fun q ↦ by
        symm
        conv_lhs => rw [h_decomp x]
        change T (∑ i : ι, ∑ l : Fin (m i), Pi.single i (Pi.single l (x i l))) j r q =
          (∑ l : Fin (m j), extract T j r l • x j l) q
        rw [map_sum]
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · rw [map_sum]
          simp only [Finset.sum_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [h_diag T j r l (x j l), Pi.smul_apply]
        · intro i _ hij
          rw [map_sum]
          simp only [Finset.sum_apply]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [h_off T hij.symm r l (x i l), Pi.zero_apply]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      right_inv A := by
        ext i r l
        change (∑ l' : Fin (m i),
          A i r l' • (Pi.single i (Pi.single l (Pi.single (z i) (1 : k))) :
            ∀ i', Fin (m i') → Fin (d i') → k) i l') (z i) = A i r l
        simp only [Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single l]
        · simp
        · intro l' _ hl'
          simp [hl'.symm]
        · intro hl
          exact absurd (Finset.mem_univ l) hl }

@[simp, grind =]
theorem intertwiningMapDirectSumPowEquivMatrix_symm_apply
    {k G ι : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite ι] {d : ι → ℕ}
    (μ : ∀ i, Representation k G (Fin (d i) → k)) [∀ i, (μ i).IsIrreducible]
    (hpair : Pairwise fun i j ↦ IsEmpty ((μ i).Equiv (μ j))) (m n : ι → ℕ)
    (A : ∀ i : ι, Matrix (Fin (n i)) (Fin (m i)) k)
    (x : ∀ i : ι, Fin (m i) → Fin (d i) → k)
    (j : ι) (r : Fin (n j)) (q : Fin (d j)) :
    (intertwiningMapDirectSumPowEquivMatrix μ hpair m n).symm A x j r q =
      ∑ l : Fin (m j), A j r l * x j l q := by
  simp [intertwiningMapDirectSumPowEquivMatrix]

/-- Every intertwining map `T` from `directSumPow μ m` to `directSumPow μ n` acts on each isotypic
component `j` via multiplication by `intertwiningMapDirectSumPowEquivMatrix μ hpair m n T j` across
the multiplicity index and the identity across `Fin (d j)`. -/
theorem apply_eq_sum_intertwiningMapDirectSumPowEquivMatrix
    {k G ι : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite ι] {d : ι → ℕ}
    (μ : ∀ i, Representation k G (Fin (d i) → k)) [∀ i, (μ i).IsIrreducible]
    (hpair : Pairwise fun i j ↦ IsEmpty ((μ i).Equiv (μ j))) (m n : ι → ℕ)
    (T : IntertwiningMap (directSumPow μ m) (directSumPow μ n))
    (x : ∀ i : ι, Fin (m i) → Fin (d i) → k)
    (j : ι) (r : Fin (n j)) (q : Fin (d j)) :
    T x j r q =
      ∑ l : Fin (m j),
        intertwiningMapDirectSumPowEquivMatrix μ hpair m n T j r l * x j l q := by
  let e := intertwiningMapDirectSumPowEquivMatrix μ hpair m n
  conv_lhs => rw [← e.symm_apply_apply T]
  exact intertwiningMapDirectSumPowEquivMatrix_symm_apply μ hpair m n (e T) x j r q

/-- **Vanishing of off-diagonal isotypic matrix blocks**: in the canonical bases
`directSumPowBasis`, the `(j, i)`-block of an intertwining map `T` vanishes whenever `j ≠ i`. -/
theorem toMatrix_intertwiningMapDirectSumPow_of_ne
    {k G ι : Type*} [Field k] [IsAlgClosed k] [Group G] [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (μ : ∀ i, Representation k G (Fin (d i) → k)) [∀ i, (μ i).IsIrreducible]
    (hpair : Pairwise fun i j ↦ IsEmpty ((μ i).Equiv (μ j))) (m n : ι → ℕ)
    (T : IntertwiningMap (directSumPow μ m) (directSumPow μ n))
    {j i : ι} (hij : j ≠ i) (kp : Fin (n j) × Fin (d j)) (lq : Fin (m i) × Fin (d i)) :
    LinearMap.toMatrix (directSumPowBasis k m d) (directSumPowBasis k n d) T.toLinearMap
        ⟨j, kp⟩ ⟨i, lq⟩ = 0 := by
  rcases kp with ⟨r, p⟩
  rcases lq with ⟨l, q⟩
  rw [LinearMap.toMatrix_apply, directSumPowBasis_repr_apply, directSumPowBasis_apply]
  change T (Pi.single i (Pi.single l (Pi.single q 1))) j r p = 0
  rw [apply_eq_sum_intertwiningMapDirectSumPowEquivMatrix μ hpair m n T]
  simp [hij]

/-- **Kronecker form of diagonal isotypic matrix blocks**: in the canonical bases
`directSumPowBasis`, the `(i, i)`-block of an intertwining map `T` equals the Kronecker product
`A^{(i)} ⊗ I_{d_i}` where `A^{(i)} = intertwiningMapDirectSumPowEquivMatrix μ hpair m n T i`. -/
theorem toMatrix_intertwiningMapDirectSumPow_diag
    {k G ι : Type*} [Field k] [IsAlgClosed k] [Group G] [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (μ : ∀ i, Representation k G (Fin (d i) → k)) [∀ i, (μ i).IsIrreducible]
    (hpair : Pairwise fun i j ↦ IsEmpty ((μ i).Equiv (μ j))) (m n : ι → ℕ)
    (T : IntertwiningMap (directSumPow μ m) (directSumPow μ n)) (i : ι) :
    Matrix.of (fun kp lq ↦
        LinearMap.toMatrix (directSumPowBasis k m d) (directSumPowBasis k n d) T.toLinearMap
          ⟨i, kp⟩ ⟨i, lq⟩) =
      Matrix.kroneckerMap (· * ·)
        (intertwiningMapDirectSumPowEquivMatrix μ hpair m n T i)
        (1 : Matrix (Fin (d i)) (Fin (d i)) k) := by
  ext ⟨r, p⟩ ⟨l, q⟩
  rw [Matrix.of_apply, Matrix.kroneckerMap_apply, LinearMap.toMatrix_apply,
    directSumPowBasis_repr_apply, directSumPowBasis_apply]
  change T (Pi.single i (Pi.single l (Pi.single q 1))) i r p =
    intertwiningMapDirectSumPowEquivMatrix μ hpair m n T i r l *
      (1 : Matrix (Fin (d i)) (Fin (d i)) k) p q
  rw [apply_eq_sum_intertwiningMapDirectSumPowEquivMatrix μ hpair m n T]
  simp only [Pi.single_eq_same]
  rw [Finset.sum_eq_single l]
  · by_cases hpq : p = q
    · subst hpq
      simp
    · simp [hpq]
  · intro l' _ hl'
    simp [hl']
  · intro hl
    exact absurd (Finset.mem_univ l) hl

end IntertwinerMatrixEquiv

/-! ### 3. Simultaneous Matrix Partition for Complex Equivariant Filters -/

section MatrixPartition

/-- Invertible change-of-basis matrix `b.toMatrix b'` bundled as an element of `GL (Fin s) k`. -/
private noncomputable def basisChangeGL {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {s : ℕ} (b b' : Module.Basis (Fin s) k V) : GL (Fin s) k where
  val := b.toMatrix b'
  inv := b'.toMatrix b
  val_inv := b.toMatrix_mul_toMatrix_flip b'
  inv_val := b'.toMatrix_mul_toMatrix_flip b

/-- Auxiliary simultaneous isotypic basis adapter for a complex finite-dimensional representation
`ρ_V`: constructs the multiplicity function `m`, equivariant equivalence `φ_V`, and coordinate
index bijection `eV`. -/
private theorem exists_isotypic_basis_adapter
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ_V : Representation ℂ G V) :
    ∃ (m : Fin (Nat.card (ConjClasses G)) → ℕ)
      (φ_V : ρ_V.Equiv (directSumPow (TauCeti.irreducibleRepresentation ℂ) m))
      (eV : (Σ i : Fin (Nat.card (ConjClasses G)),
        Fin (m i) × Fin (TauCeti.characterDegree ℂ i)) ≃ Fin (Module.finrank ℂ V)),
      let B_m := directSumPowBasis ℂ m (TauCeti.characterDegree ℂ)
      let bV' := (B_m.map φ_V.symm.toLinearEquiv).reindex eV
      ∀ (i : Fin (Nat.card (ConjClasses G)))
        (lq : Fin (m i) × Fin (TauCeti.characterDegree ℂ i)) (x : V),
        bV' (eV ⟨i, lq⟩) = φ_V.symm (B_m ⟨i, lq⟩) ∧
          bV'.repr x (eV ⟨i, lq⟩) = B_m.repr (φ_V x) ⟨i, lq⟩ := by
  obtain ⟨m, ⟨φ_V⟩⟩ := exists_equiv_directSumPow_irreducibleRepresentation ρ_V
  let B_m := directSumPowBasis ℂ m (TauCeti.characterDegree ℂ)
  let B_raw := B_m.map φ_V.symm.toLinearEquiv
  have hcard : Fintype.card (Σ i : Fin (Nat.card (ConjClasses G)),
      Fin (m i) × Fin (TauCeti.characterDegree ℂ i)) =
      Fintype.card (Fin (Module.finrank ℂ V)) := by
    rw [← Module.finrank_eq_card_basis B_raw, Fintype.card_fin]
  let eV := Fintype.equivOfCardEq hcard
  refine ⟨m, φ_V, eV, fun i lq x ↦ ⟨?_, ?_⟩⟩
  · simp
  · simp only [Module.Basis.repr_reindex_apply, Module.Basis.map_repr,
      LinearEquiv.trans_apply, eV.symm_apply_apply]
    rfl

/-- Injectivity of `M ↦ Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin d) (Fin d) k)` when
`0 < d`. -/
private theorem kronecker_one_right_injective {k : Type*} [Semiring k] {n m d : ℕ} (hd : 0 < d)
    {M N : Matrix (Fin n) (Fin m) k}
    (h : Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin d) (Fin d) k) =
      Matrix.kroneckerMap (· * ·) N (1 : Matrix (Fin d) (Fin d) k)) :
    M = N := by
  let z : Fin d := ⟨0, hd⟩
  ext r l
  have hentry := congrFun (congrFun h (r, z)) (l, z)
  simpa [Matrix.kroneckerMap_apply] using hentry

/-- Simultaneous block-diagonalization of `ρ_V` into `1 ⊗ μ_i(u)` under `basisChangeGL bV bV'`. -/
private theorem submatrix_basisChangeGL_rep_eq_blockDiagonal
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V]
    (ρ_V : Representation ℂ G V)
    (bV : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (m : Fin (Nat.card (ConjClasses G)) → ℕ)
    (φ_V : ρ_V.Equiv (directSumPow (TauCeti.irreducibleRepresentation ℂ) m))
    (eV : (Σ i : Fin (Nat.card (ConjClasses G)),
      Fin (m i) × Fin (TauCeti.characterDegree ℂ i)) ≃ Fin (Module.finrank ℂ V))
    (hbV : ∀ (i : Fin (Nat.card (ConjClasses G)))
      (lq : Fin (m i) × Fin (TauCeti.characterDegree ℂ i)) (x : V),
      ((directSumPowBasis ℂ m (TauCeti.characterDegree ℂ)).map
          φ_V.symm.toLinearEquiv |>.reindex eV) (eV ⟨i, lq⟩) =
        φ_V.symm (directSumPowBasis ℂ m (TauCeti.characterDegree ℂ) ⟨i, lq⟩) ∧
      ((directSumPowBasis ℂ m (TauCeti.characterDegree ℂ)).map
          φ_V.symm.toLinearEquiv |>.reindex eV).repr x (eV ⟨i, lq⟩) =
        (directSumPowBasis ℂ m (TauCeti.characterDegree ℂ)).repr (φ_V x) ⟨i, lq⟩)
    (u : G) :
    let B_m := directSumPowBasis ℂ m (TauCeti.characterDegree ℂ)
    let bV' := (B_m.map φ_V.symm.toLinearEquiv).reindex eV
    let Q := basisChangeGL bV bV'
    (((Q⁻¹ : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ) *
      LinearMap.toMatrix bV bV (ρ_V u) *
      (Q : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)).submatrix eV eV) =
    Matrix.blockDiagonal' fun i ↦
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)
        (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
          (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
          (TauCeti.irreducibleRepresentation ℂ i u)) := by
  intro B_m bV' Q
  have hconj : (Q⁻¹ : Matrix _ _ ℂ) * LinearMap.toMatrix bV bV (ρ_V u) * (Q : Matrix _ _ ℂ) =
      LinearMap.toMatrix bV' bV' (ρ_V u) := by
    rw [← Matrix.GeneralLinearGroup.coe_inv Q]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bV' bV bV' bV (ρ_V u)
  ext ⟨j, rp⟩ ⟨i, lq⟩
  rcases rp with ⟨r, p⟩
  rcases lq with ⟨l, q⟩
  rw [Matrix.submatrix_apply, hconj, LinearMap.toMatrix_apply, (hbV i (l, q) 0).1,
    (hbV j (r, p) _).2]
  have hinter : φ_V (ρ_V u (φ_V.symm (B_m ⟨i, (l, q)⟩))) =
      directSumPow (TauCeti.irreducibleRepresentation ℂ) m u (B_m ⟨i, (l, q)⟩) := by
    have h1 := LinearMap.congr_fun (φ_V.isIntertwining' u) (φ_V.symm (B_m ⟨i, (l, q)⟩))
    simpa only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap,
      Representation.Equiv.apply_symm_apply] using h1
  rw [hinter, directSumPowBasis_repr_apply, directSumPow_apply, directSumPowBasis_apply]
  by_cases hij : j = i
  · subst hij
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, LinearMap.toMatrix_apply]
    simp only [Pi.single_eq_same, Pi.basisFun_apply, Pi.basisFun_repr]
    by_cases hrl : r = l
    · subst hrl
      simp
    · simp [hrl]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    simp [hij]

/-- **Equivariant filter partition**: for any finite-dimensional complex representations `ρ_V` and
`ρ_W` of a finite group `G` and bases `bV` of `V` and `bW` of `W`, there exist isotypic multiplicity
functions `m, n`, block-coordinate equivalences `eV, eW`, and `ψ`- and `g`-independent invertible
matrices `Q_in` and `Q_out` simultaneously block-diagonalizing `ρ_V` and `ρ_W` into their
irreducible blocks such that for every equivariant filter `ψ : G → (V →ₗ[ℂ] W)`, the transformed
matrix `κ g = Q_out⁻¹ [ψ g] Q_in` has vanishing off-diagonal isotypic blocks (`j ≠ i`) and diagonal
isotypic blocks of Kronecker form `A i g ⊗ I_{d_i}` for a uniquely determined matrix family `A`. -/
theorem exists_invertible_matrices_kronecker_filter_partition
    {G V W : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ_V : Representation ℂ G V) (ρ_W : Representation ℂ G W)
    (bV : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (bW : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W) :
    ∃ (m n : Fin (Nat.card (ConjClasses G)) → ℕ)
      (eV : (Σ i : Fin (Nat.card (ConjClasses G)),
        Fin (m i) × Fin (TauCeti.characterDegree ℂ i)) ≃ Fin (Module.finrank ℂ V))
      (eW : (Σ j : Fin (Nat.card (ConjClasses G)),
        Fin (n j) × Fin (TauCeti.characterDegree ℂ j)) ≃ Fin (Module.finrank ℂ W))
      (Q_in : GL (Fin (Module.finrank ℂ V)) ℂ)
      (Q_out : GL (Fin (Module.finrank ℂ W)) ℂ),
      (∀ i : Fin (Nat.card (ConjClasses G)), 0 < TauCeti.characterDegree ℂ i) ∧
      Nonempty (ρ_V.Equiv (directSumPow (TauCeti.irreducibleRepresentation ℂ) m)) ∧
      Nonempty (ρ_W.Equiv (directSumPow (TauCeti.irreducibleRepresentation ℂ) n)) ∧
      (∀ u : G,
        (((Q_in⁻¹ : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ) *
          LinearMap.toMatrix bV bV (ρ_V u) *
          (Q_in : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)).submatrix
            eV eV) =
        Matrix.blockDiagonal' fun i ↦
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)
            (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
              (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
              (TauCeti.irreducibleRepresentation ℂ i u))) ∧
      (∀ u : G,
        (((Q_out⁻¹ : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ) *
          LinearMap.toMatrix bW bW (ρ_W u) *
          (Q_out : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)).submatrix
            eW eW) =
        Matrix.blockDiagonal' fun j ↦
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)
            (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ j)))
              (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ j)))
              (TauCeti.irreducibleRepresentation ℂ j u))) ∧
      ∀ ψ : G → (V →ₗ[ℂ] W), IsEquivariantFilter ρ_V ρ_W ψ →
        let κ : G → Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ V)) ℂ :=
          fun g ↦ (Q_out⁻¹ : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ) *
            LinearMap.toMatrix bV bW (ψ g) *
            (Q_in : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)
        ∃! A : ∀ i : Fin (Nat.card (ConjClasses G)), G → Matrix (Fin (n i)) (Fin (m i)) ℂ,
          ∀ g : G,
            (∀ j i : Fin (Nat.card (ConjClasses G)), j ≠ i →
              ∀ (kp : Fin (n j) × Fin (TauCeti.characterDegree ℂ j))
                (lq : Fin (m i) × Fin (TauCeti.characterDegree ℂ i)),
                κ g (eW ⟨j, kp⟩) (eV ⟨i, lq⟩) = 0) ∧
            ∀ i : Fin (Nat.card (ConjClasses G)),
              Matrix.of (fun kp lq ↦ κ g (eW ⟨i, kp⟩) (eV ⟨i, lq⟩)) =
                Matrix.kroneckerMap (· * ·) (A i g)
                  (1 : Matrix (Fin (TauCeti.characterDegree ℂ i))
                    (Fin (TauCeti.characterDegree ℂ i)) ℂ) := by
  obtain ⟨m, φ_V, eV, hbV⟩ := exists_isotypic_basis_adapter ρ_V
  obtain ⟨n, φ_W, eW, hbW⟩ := exists_isotypic_basis_adapter ρ_W
  let B_m := directSumPowBasis ℂ m (TauCeti.characterDegree ℂ)
  let B_n := directSumPowBasis ℂ n (TauCeti.characterDegree ℂ)
  let bV' := (B_m.map φ_V.symm.toLinearEquiv).reindex eV
  let bW' := (B_n.map φ_W.symm.toLinearEquiv).reindex eW
  let Q_in := basisChangeGL bV bV'
  let Q_out := basisChangeGL bW bW'
  have hdeg : ∀ i : Fin (Nat.card (ConjClasses G)), 0 < TauCeti.characterDegree ℂ i :=
    TauCeti.characterDegree_pos ℂ
  have hpair := TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation (G := G) ℂ
  have hdiagV : ∀ u : G,
      (((Q_in⁻¹ : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ) *
        LinearMap.toMatrix bV bV (ρ_V u) *
        (Q_in : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)).submatrix
          eV eV) =
      Matrix.blockDiagonal' fun i ↦
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)
          (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
            (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
            (TauCeti.irreducibleRepresentation ℂ i u)) :=
    submatrix_basisChangeGL_rep_eq_blockDiagonal ρ_V bV m φ_V eV hbV
  have hdiagW : ∀ u : G,
      (((Q_out⁻¹ : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ) *
        LinearMap.toMatrix bW bW (ρ_W u) *
        (Q_out : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)).submatrix
          eW eW) =
      Matrix.blockDiagonal' fun j ↦
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)
          (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ j)))
            (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ j)))
            (TauCeti.irreducibleRepresentation ℂ j u)) :=
    submatrix_basisChangeGL_rep_eq_blockDiagonal ρ_W bW n φ_W eW hbW
  refine ⟨m, n, eV, eW, Q_in, Q_out, hdeg, ⟨φ_V⟩, ⟨φ_W⟩, hdiagV, hdiagW, fun ψ hψ ↦ ?_⟩
  intro κ
  let T : G → IntertwiningMap
      (directSumPow (TauCeti.irreducibleRepresentation ℂ) m)
      (directSumPow (TauCeti.irreducibleRepresentation ℂ) n) :=
    fun g ↦ φ_W.toIntertwiningMap.comp
      ((⟨ψ g, (isEquivariantFilter_iff.mp hψ) g⟩ : IntertwiningMap ρ_V ρ_W).comp
        φ_V.symm.toIntertwiningMap)
  let A : ∀ i : Fin (Nat.card (ConjClasses G)), G → Matrix (Fin (n i)) (Fin (m i)) ℂ :=
    fun i g ↦ intertwiningMapDirectSumPowEquivMatrix
      (TauCeti.irreducibleRepresentation ℂ) hpair m n (T g) i
  have hκ_entry : ∀ (g : G) (j i : Fin (Nat.card (ConjClasses G)))
      (kp : Fin (n j) × Fin (TauCeti.characterDegree ℂ j))
      (lq : Fin (m i) × Fin (TauCeti.characterDegree ℂ i)),
      κ g (eW ⟨j, kp⟩) (eV ⟨i, lq⟩) =
        LinearMap.toMatrix B_m B_n (T g).toLinearMap ⟨j, kp⟩ ⟨i, lq⟩ := by
    intro g j i kp lq
    have hconj : κ g = LinearMap.toMatrix bV' bW' (ψ g) := by
      dsimp only [κ]
      rw [← Matrix.GeneralLinearGroup.coe_inv Q_out]
      exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bV' bV bW' bW (ψ g)
    rw [hconj, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      (hbV i lq 0).1, (hbW j kp _).2]
    rfl
  refine ⟨A, fun g ↦ ⟨fun j i hij kp lq ↦ ?_, fun i ↦ ?_⟩, fun A' hA' ↦ ?_⟩
  · rw [hκ_entry]
    exact toMatrix_intertwiningMapDirectSumPow_of_ne
      (TauCeti.irreducibleRepresentation ℂ) hpair m n (T g) hij kp lq
  · have hdiag := toMatrix_intertwiningMapDirectSumPow_diag
      (TauCeti.irreducibleRepresentation ℂ) hpair m n (T g) i
    rw [← hdiag]
    ext kp lq
    simp [hκ_entry, B_m, B_n]
  · funext i g
    have heq : Matrix.kroneckerMap (· * ·) (A' i g)
          (1 : Matrix (Fin (TauCeti.characterDegree ℂ i))
            (Fin (TauCeti.characterDegree ℂ i)) ℂ) =
        Matrix.kroneckerMap (· * ·) (A i g)
          (1 : Matrix (Fin (TauCeti.characterDegree ℂ i))
            (Fin (TauCeti.characterDegree ℂ i)) ℂ) := by
      rw [← (hA' g).2 i]
      have hdiag := toMatrix_intertwiningMapDirectSumPow_diag
        (TauCeti.irreducibleRepresentation ℂ) hpair m n (T g) i
      rw [← hdiag]
      ext kp lq
      simp [hκ_entry, B_m, B_n]
    exact kronecker_one_right_injective (hdeg i) heq

/-- **Self-representation equivariant filter block-diagonalization**: when the input and output
representations coincide (`ρ_V = ρ_W` on `V` with basis `bV`), a single `ψ`- and `g`-independent
invertible matrix `Q : GL (Fin (Module.finrank ℂ V)) ℂ` simultaneously conjugates `ρ_V` into its
isotypic irreducible blocks and conjugates every equivariant filter `ψ g` into
`Matrix.blockDiagonal'` of Kronecker products `A i g ⊗ I_{d_i}` for a uniquely determined family
`A i g : Matrix (Fin (m i)) (Fin (m i)) ℂ`. -/
theorem exists_invertible_matrix_self_kronecker_filter_partition
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ_V : Representation ℂ G V)
    (bV : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) :
    ∃ (m : Fin (Nat.card (ConjClasses G)) → ℕ)
      (eV : (Σ i : Fin (Nat.card (ConjClasses G)),
        Fin (m i) × Fin (TauCeti.characterDegree ℂ i)) ≃ Fin (Module.finrank ℂ V))
      (Q : GL (Fin (Module.finrank ℂ V)) ℂ),
      (∀ i : Fin (Nat.card (ConjClasses G)), 0 < TauCeti.characterDegree ℂ i) ∧
      Nonempty (ρ_V.Equiv (directSumPow (TauCeti.irreducibleRepresentation ℂ) m)) ∧
      (∀ u : G,
        (((Q⁻¹ : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ) *
          LinearMap.toMatrix bV bV (ρ_V u) *
          (Q : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)).submatrix
            eV eV) =
        Matrix.blockDiagonal' fun i ↦
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)
            (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
              (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
              (TauCeti.irreducibleRepresentation ℂ i u))) ∧
      ∀ ψ : G → (V →ₗ[ℂ] V), IsEquivariantFilter ρ_V ρ_V ψ →
        ∃! A : ∀ i : Fin (Nat.card (ConjClasses G)), G → Matrix (Fin (m i)) (Fin (m i)) ℂ,
          ∀ g : G,
            (((Q⁻¹ : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ) *
              LinearMap.toMatrix bV bV (ψ g) *
              (Q : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)).submatrix
                eV eV) =
            Matrix.blockDiagonal' fun i ↦
              Matrix.kroneckerMap (· * ·) (A i g)
                (1 : Matrix (Fin (TauCeti.characterDegree ℂ i))
                  (Fin (TauCeti.characterDegree ℂ i)) ℂ) := by
  obtain ⟨m, φ_V, eV, hbV⟩ := exists_isotypic_basis_adapter ρ_V
  let B_m := directSumPowBasis ℂ m (TauCeti.characterDegree ℂ)
  let bV' := (B_m.map φ_V.symm.toLinearEquiv).reindex eV
  let Q := basisChangeGL bV bV'
  have hdeg : ∀ i : Fin (Nat.card (ConjClasses G)), 0 < TauCeti.characterDegree ℂ i :=
    TauCeti.characterDegree_pos ℂ
  have hpair := TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation (G := G) ℂ
  have hdiagV : ∀ u : G,
      (((Q⁻¹ : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ) *
        LinearMap.toMatrix bV bV (ρ_V u) *
        (Q : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)).submatrix
          eV eV) =
      Matrix.blockDiagonal' fun i ↦
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)
          (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
            (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
            (TauCeti.irreducibleRepresentation ℂ i u)) :=
    submatrix_basisChangeGL_rep_eq_blockDiagonal ρ_V bV m φ_V eV hbV
  refine ⟨m, eV, Q, hdeg, ⟨φ_V⟩, hdiagV, fun ψ hψ ↦ ?_⟩
  let T : G → IntertwiningMap
      (directSumPow (TauCeti.irreducibleRepresentation ℂ) m)
      (directSumPow (TauCeti.irreducibleRepresentation ℂ) m) :=
    fun g ↦ φ_V.toIntertwiningMap.comp
      ((⟨ψ g, (isEquivariantFilter_iff.mp hψ) g⟩ : IntertwiningMap ρ_V ρ_V).comp
        φ_V.symm.toIntertwiningMap)
  let A : ∀ i : Fin (Nat.card (ConjClasses G)), G → Matrix (Fin (m i)) (Fin (m i)) ℂ :=
    fun i g ↦ intertwiningMapDirectSumPowEquivMatrix
      (TauCeti.irreducibleRepresentation ℂ) hpair m m (T g) i
  have h_sub : ∀ (g : G) (j i : Fin (Nat.card (ConjClasses G)))
      (kp : Fin (m j) × Fin (TauCeti.characterDegree ℂ j))
      (lq : Fin (m i) × Fin (TauCeti.characterDegree ℂ i)),
      (((Q⁻¹ : Matrix _ _ ℂ) * LinearMap.toMatrix bV bV (ψ g) * (Q : Matrix _ _ ℂ)).submatrix
        eV eV) ⟨j, kp⟩ ⟨i, lq⟩ =
        LinearMap.toMatrix B_m B_m (T g).toLinearMap ⟨j, kp⟩ ⟨i, lq⟩ := by
    intro g j i kp lq
    have hconj : (Q⁻¹ : Matrix _ _ ℂ) * LinearMap.toMatrix bV bV (ψ g) * (Q : Matrix _ _ ℂ) =
        LinearMap.toMatrix bV' bV' (ψ g) := by
      rw [← Matrix.GeneralLinearGroup.coe_inv Q]
      exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bV' bV bV' bV (ψ g)
    rw [Matrix.submatrix_apply, hconj, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      (hbV i lq 0).1, (hbV j kp _).2]
    rfl
  have hA_eq : ∀ g : G,
      (((Q⁻¹ : Matrix _ _ ℂ) * LinearMap.toMatrix bV bV (ψ g) * (Q : Matrix _ _ ℂ)).submatrix
        eV eV) =
      Matrix.blockDiagonal' fun i ↦
        Matrix.kroneckerMap (· * ·) (A i g)
          (1 : Matrix (Fin (TauCeti.characterDegree ℂ i))
            (Fin (TauCeti.characterDegree ℂ i)) ℂ) := by
    intro g
    ext ⟨j, kp⟩ ⟨i, lq⟩
    rw [h_sub]
    by_cases hij : j = i
    · subst hij
      have hdiag := congrFun (congrFun (toMatrix_intertwiningMapDirectSumPow_diag
        (TauCeti.irreducibleRepresentation ℂ) hpair m m (T g) j) kp) lq
      simpa using hdiag
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
      exact toMatrix_intertwiningMapDirectSumPow_of_ne
        (TauCeti.irreducibleRepresentation ℂ) hpair m m (T g) hij kp lq
  refine ⟨A, hA_eq, fun A' hA' ↦ funext fun i ↦ funext fun g ↦ ?_⟩
  refine kronecker_one_right_injective (hdeg i) ?_
  ext kp lq
  have h1 := congrFun (congrFun (hA' g) ⟨i, kp⟩) ⟨i, lq⟩
  rw [hA_eq g] at h1
  simpa using h1.symm

/-- **Multiplicity-one scalar block specialization**: when `m_i = n_i = 1`, reindexing the Kronecker
product `A ⊗ I_d` along `p ↦ (0, p)` yields the scalar matrix `(A 0 0) • I_d`. -/
theorem kronecker_fin_one_eq_smul_one {k : Type*} [Semiring k]
    (A : Matrix (Fin 1) (Fin 1) k) (d : ℕ) :
    (Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin d) (Fin d) k)).submatrix
        (fun p : Fin d ↦ ((0 : Fin 1), p)) (fun q : Fin d ↦ ((0 : Fin 1), q)) =
      A 0 0 • (1 : Matrix (Fin d) (Fin d) k) := by
  ext p q
  simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, smul_eq_mul]

end MatrixPartition

/-! ### 4. Parameter-Space Dimension of Equivariant Filters -/

section FilterSubmodule

section General

variable {k G V W : Type*} [CommSemiring k] [Group G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- The `k`-submodule of equivariant operator-valued filters `ψ : G → (V →ₗ[k] W)` satisfying
`IsEquivariantFilter ρ_V ρ_W ψ`. -/
@[nolint defsWithUnderscore]
def equivariantFilterSubmodule (ρ_V : Representation k G V) (ρ_W : Representation k G W) :
    Submodule k (G → (V →ₗ[k] W)) where
  carrier := {ψ | IsEquivariantFilter ρ_V ρ_W ψ}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isEquivariantFilter_iff]
    intro x u
    simp
  add_mem' {ψ₁ ψ₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, isEquivariantFilter_iff] at h₁ h₂ ⊢
    intro x u
    simp [LinearMap.add_comp, LinearMap.comp_add, h₁ x u, h₂ x u]
  smul_mem' c {ψ} h := by
    rw [Set.mem_ofPred_eq, isEquivariantFilter_iff] at h ⊢
    intro x u
    simp [LinearMap.smul_comp, LinearMap.comp_smul, h x u]

/-- Defining carrier formula for `equivariantFilterSubmodule`. -/
theorem equivariantFilterSubmodule_def (ρ_V : Representation k G V) (ρ_W : Representation k G W) :
    (equivariantFilterSubmodule ρ_V ρ_W : Set (G → (V →ₗ[k] W))) =
      {ψ | IsEquivariantFilter ρ_V ρ_W ψ} := (rfl)

@[simp, grind =]
theorem mem_equivariantFilterSubmodule_iff {ρ_V : Representation k G V}
    {ρ_W : Representation k G W} {ψ : G → (V →ₗ[k] W)} :
    ψ ∈ equivariantFilterSubmodule ρ_V ρ_W ↔ IsEquivariantFilter ρ_V ρ_W ψ := Iff.rfl

/-- Canonical `k`-linear equivalence identifying the submodule `equivariantFilterSubmodule ρ_V ρ_W`
with functions `G → IntertwiningMap ρ_V ρ_W`. -/
@[nolint defsWithUnderscore]
def equivariantFilterSubmoduleEquivFunIntertwiningMap
    (ρ_V : Representation k G V) (ρ_W : Representation k G W) :
    equivariantFilterSubmodule ρ_V ρ_W ≃ₗ[k] (G → IntertwiningMap ρ_V ρ_W) where
  toFun ψ g := ⟨ψ.1 g, (isEquivariantFilter_iff.mp ψ.2) g⟩
  invFun F := ⟨fun g ↦ (F g).toLinearMap, isEquivariantFilter_iff.mpr fun g ↦ (F g).isIntertwining'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Defining formula for `equivariantFilterSubmoduleEquivFunIntertwiningMap`. -/
theorem equivariantFilterSubmoduleEquivFunIntertwiningMap_def
    (ρ_V : Representation k G V) (ρ_W : Representation k G W)
    (ψ : equivariantFilterSubmodule ρ_V ρ_W) (g : G) :
    (equivariantFilterSubmoduleEquivFunIntertwiningMap ρ_V ρ_W ψ g).toLinearMap = ψ.1 g := (rfl)

@[simp, grind =]
theorem equivariantFilterSubmoduleEquivFunIntertwiningMap_apply
    (ρ_V : Representation k G V) (ρ_W : Representation k G W)
    (ψ : equivariantFilterSubmodule ρ_V ρ_W) (g : G) (v : V) :
    equivariantFilterSubmoduleEquivFunIntertwiningMap ρ_V ρ_W ψ g v = ψ.1 g v := (rfl)

@[simp, grind =]
theorem equivariantFilterSubmoduleEquivFunIntertwiningMap_symm_apply
    (ρ_V : Representation k G V) (ρ_W : Representation k G W)
    (F : G → IntertwiningMap ρ_V ρ_W) (g : G) :
    ((equivariantFilterSubmoduleEquivFunIntertwiningMap ρ_V ρ_W).symm F).1 g =
      (F g).toLinearMap := (rfl)

end General

/-- Linear equivalence on `IntertwiningMap` induced by equivariant equivalences on source and
target. -/
private def intertwiningMapCongr {k G V₁ V₂ W₁ W₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (eV : ρ₁.Equiv ρ₂) (eW : σ₁.Equiv σ₂) :
    IntertwiningMap ρ₁ σ₁ ≃ₗ[k] IntertwiningMap ρ₂ σ₂ where
  toFun T := eW.toIntertwiningMap.comp (T.comp eV.symm.toIntertwiningMap)
  invFun S := eW.symm.toIntertwiningMap.comp (S.comp eV.toIntertwiningMap)
  map_add' T₁ T₂ := by
    ext v
    simp
  map_smul' c T := by
    ext v
    simp
  left_inv T := by
    ext v
    simp
  right_inv S := by
    ext v
    simp

/-- **Complex parameter dimension of the equivariant filter space**: when `ρ_V` and `ρ_W` decompose
along `TauCeti.irreducibleRepresentation ℂ` with multiplicities `m` and `n`, the complex dimension
of `equivariantFilterSubmodule ρ_V ρ_W` equals `|G| * ∑ i, m i * n i`. -/
theorem finrank_equivariantFilterSubmodule_complex
    {G V W : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ_V : Representation ℂ G V} {ρ_W : Representation ℂ G W}
    {m n : Fin (Nat.card (ConjClasses G)) → ℕ}
    (eV : ρ_V.Equiv (directSumPow (TauCeti.irreducibleRepresentation ℂ) m))
    (eW : ρ_W.Equiv (directSumPow (TauCeti.irreducibleRepresentation ℂ) n)) :
    Module.finrank ℂ (equivariantFilterSubmodule ρ_V ρ_W) =
      Nat.card G * ∑ i : Fin (Nat.card (ConjClasses G)), m i * n i := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hpair := TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation (G := G) ℂ
  let eInt : IntertwiningMap ρ_V ρ_W ≃ₗ[ℂ]
      (∀ i : Fin (Nat.card (ConjClasses G)), Matrix (Fin (n i)) (Fin (m i)) ℂ) :=
    (intertwiningMapCongr eV eW).trans
      (intertwiningMapDirectSumPowEquivMatrix (TauCeti.irreducibleRepresentation ℂ) hpair m n)
  let eAll : equivariantFilterSubmodule ρ_V ρ_W ≃ₗ[ℂ]
      (G → ∀ i : Fin (Nat.card (ConjClasses G)), Matrix (Fin (n i)) (Fin (m i)) ℂ) :=
    (equivariantFilterSubmoduleEquivFunIntertwiningMap ρ_V ρ_W).trans
      (LinearEquiv.piCongrRight fun _ ↦ eInt)
  rw [LinearEquiv.finrank_eq eAll, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul, Module.finrank_pi_fintype]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin,
    Nat.mul_comm]

/-- **Complex parameter dimension of the unconstrained filter space**: under the same isotypic
decompositions `eV` and `eW`, the full unconstrained filter space `G → (V →ₗ[ℂ] W)` has complex
dimension `|G| * (∑ i, m i * d_i) * (∑ j, n j * d_j)`, where `d_i = TauCeti.characterDegree ℂ i`. -/
theorem finrank_unconstrainedFilterSpace_complex
    {G V W : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ_V : Representation ℂ G V} {ρ_W : Representation ℂ G W}
    {m n : Fin (Nat.card (ConjClasses G)) → ℕ}
    (eV : ρ_V.Equiv (directSumPow (TauCeti.irreducibleRepresentation ℂ) m))
    (eW : ρ_W.Equiv (directSumPow (TauCeti.irreducibleRepresentation ℂ) n)) :
    Module.finrank ℂ (G → (V →ₗ[ℂ] W)) =
      Nat.card G *
        (∑ i : Fin (Nat.card (ConjClasses G)), m i * TauCeti.characterDegree ℂ i) *
        (∑ j : Fin (Nat.card (ConjClasses G)), n j * TauCeti.characterDegree ℂ j) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have : FiniteDimensional ℂ V := eV.toLinearEquiv.symm.finiteDimensional
  have : FiniteDimensional ℂ W := eW.toLinearEquiv.symm.finiteDimensional
  have hV : Module.finrank ℂ V =
      ∑ i : Fin (Nat.card (ConjClasses G)), m i * TauCeti.characterDegree ℂ i := by
    rw [LinearEquiv.finrank_eq eV.toLinearEquiv,
      Module.finrank_eq_card_basis (directSumPowBasis ℂ m (TauCeti.characterDegree ℂ)),
      Fintype.card_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hW : Module.finrank ℂ W =
      ∑ j : Fin (Nat.card (ConjClasses G)), n j * TauCeti.characterDegree ℂ j := by
    rw [LinearEquiv.finrank_eq eW.toLinearEquiv,
      Module.finrank_eq_card_basis (directSumPowBasis ℂ n (TauCeti.characterDegree ℂ)),
      Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hLin : Module.finrank ℂ (V →ₗ[ℂ] W) = Module.finrank ℂ V * Module.finrank ℂ W := by
    rw [(LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ W)).finrank_eq,
      Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_comm]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul, hLin, hV, hW, Nat.mul_assoc]

end FilterSubmodule

end Papers.arxiv_2507_08397
