module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail S. Arbatskiy, Maksim V. Kukushkin,
   Dmitriy E. Balandin, Alexey V. Churov, "Natural methods of unsupervised topological
   alignment", arXiv:2510.26631v2, https://arxiv.org/abs/2510.26631v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KNumericalRange.ComplexStiefel
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2510_26631.GeneralizedEigenproblem
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import PaperLib.Analysis.InnerProductSpace.RayleighTrace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# Rayleigh Optimization on Complex `B`-Stiefel Manifolds

Subsection 3.1.1 Part 2 (`B`-Stiefel manifold `X^* B X = I_m`, congruence homeomorphism, `C^r`
submanifold structure, component-wise Rayleigh trace bounds, and trace modulus minimization) of
*Natural methods of unsupervised topological alignment* (`arXiv:2510.26631v2`) under standard Lean
axioms.

## Source correspondence
- Manifold remarks (lines 505, 571–573, 634): `Matrix.stiefelSet`,
  `Matrix.weightedComplexStiefelSet`, `bStiefelZeroMeanSet`,
  `Matrix.weightedComplexStiefelHomeomorph`, `isManifold_weightedComplexStiefelSet`.
- Theorem 3 (`\label{T3}`, eqs. `\eqref{7y}`, `\eqref{12p}`, lines 507–640): `isLeast_sum_*`,
  `isGreatest_sum_*`, `exists_sorted_eigenvalues_min_max_of_hasCompleteBOrthonormalEigenbasis`.
- Lemma 2 (`\label{L2}`, eq. `\eqref{argmin_modulus_final}`, lines 649–681): `isLeast_norm_sum_*`,
  `sInf_norm_sum_cInner_bStiefelZeroMeanSet`, `lemma2_non_bijective_counterexample`,
  `rayleighOptimization_nonHermitian_witness`.

## Formalization Notes
- Lemma 2 (`\label{L2}`, lines 649–681, eqs. `\eqref{argmin_modulus_final}`, `\eqref{perm_step}`,
  `arXiv:2510.26631v2`): non-bijective matching (`\forall j \le m, \exists p, q \le m`) lets
  repeated parts share an index; `lemma2_non_bijective_counterexample` (`n = 4`, `m = 2`, `B = 1`,
  `\lambda = (1 + i, 1 + 2i, 2 + i)`) attains `\sqrt{7837 / 625} < \sqrt{13}`. Bijections on
  `\mathrm{Fin}\,m` restore Lemma 2 (`isLeast_norm_sum_*`) and hold automatically in §3.1.2.
-/
public section
open scoped ComplexOrder ContDiff InnerProductSpace Manifold Matrix
namespace Papers.arxiv_2510_26631
/-- `U ∈ Matrix.stiefelSet (Fin n) (Fin m) ℂ` iff its columns are orthonormal in
`EuclideanSpace ℂ (Fin n)`. -/
theorem mem_stiefelSet_iff_orthonormal {n m : ℕ} {U : Matrix (Fin n) (Fin m) ℂ} :
    U ∈ Matrix.stiefelSet (Fin n) (Fin m) ℂ ↔ Orthonormal ℂ (colVec U) := by
  have hid (x : EuclideanSpace ℂ (Fin n)) :
      Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℂ) x = x := by ext s; simp
  rw [Matrix.mem_stiefelSet_iff,
    show Uᴴ * U = Uᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * U by rw [Matrix.mul_one],
    conjTranspose_mul_mul_eq_one_iff_isBOrthonormal, isBOrthonormal_iff_ite, orthonormal_iff_ite]
  exact ⟨fun h j k ↦ by simpa [bInner_def, hid, eq_comm] using h k j,
    fun h j k ↦ by simpa [bInner_def, hid, eq_comm] using h k j⟩
/-- Real-slice bridge from `TauCeti.stiefel` into `Matrix.stiefelSet (Fin n) (Fin m) ℂ`. -/
theorem mem_stiefelSet_of_mem_stiefel {n m : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) m) :
    (Matrix.of fun i j ↦ ((v j i : ℝ) : ℂ)) ∈ Matrix.stiefelSet (Fin n) (Fin m) ℂ := by
  rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite] at hv
  rw [mem_stiefelSet_iff_orthonormal, orthonormal_iff_ite]; intro j k
  let U : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun i q ↦ ((v q i : ℝ) : ℂ)
  have hinner : ⟪colVec U j, colVec U k⟫_ℂ = ((⟪v j, v k⟫_ℝ : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [U, colVec_apply, mul_comm]
  rw [hinner, hv j k]; split_ifs <;> simp
/-- The zero-mean `B`-Stiefel set `\{X \mid X^* B X = I_m \wedge X^* B \mathbf{1} = 0\}`. -/
def bStiefelZeroMeanSet {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    Set (Matrix (Fin n) (Fin m) ℂ) :=
  {X ∈ Matrix.weightedComplexStiefelSet B (Fin m) | (Xᴴ * B) *ᵥ 1 = 0}
/-- Definitional unfolding of `bStiefelZeroMeanSet`. -/
theorem bStiefelZeroMeanSet_def {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    bStiefelZeroMeanSet (m := m) B =
      {X ∈ Matrix.weightedComplexStiefelSet B (Fin m) | (Xᴴ * B) *ᵥ 1 = 0} := by rfl
/-- Membership characterization for `bStiefelZeroMeanSet`. -/
@[simp, grind =] theorem mem_bStiefelZeroMeanSet_iff {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    {X : Matrix (Fin n) (Fin m) ℂ} :
    X ∈ bStiefelZeroMeanSet B ↔ Xᴴ * B * X = 1 ∧ (Xᴴ * B) *ᵥ 1 = 0 :=
  and_congr_left' Matrix.mem_weightedComplexStiefelSet_iff
/-- `bStiefelZeroMeanSet B` is closed in `Matrix (Fin n) (Fin m) ℂ`. -/
theorem isClosed_bStiefelZeroMeanSet {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    IsClosed (bStiefelZeroMeanSet (m := m) B) :=
  (Matrix.isClosed_weightedComplexStiefelSet B).inter <| isClosed_eq
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mulVec
      continuous_const) continuous_const
/-- `bStiefelZeroMeanSet B` is compact whenever `B` is positive definite. -/
theorem isCompact_bStiefelZeroMeanSet {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) :
    IsCompact (bStiefelZeroMeanSet (m := m) B) :=
  (Matrix.isCompact_weightedComplexStiefelSet hB).of_isClosed_subset
    (isClosed_bStiefelZeroMeanSet B) fun _ hX ↦ hX.1
private abbrev UpperPair (m : ℕ) : Type := {p : Fin m × Fin m // p.1 < p.2}
private noncomputable def unitaryGramMap (n m : ℕ) (v : Fin m → EuclideanSpace ℂ (Fin n)) :
    (Fin m → ℝ) × (UpperPair m → ℂ) := (fun i ↦ (⟪v i, v i⟫_ℂ).re, fun p ↦ ⟪v p.1.1, v p.1.2⟫_ℂ)
private theorem contDiff_unitaryGramMap {n m : ℕ} {r : ℕ∞ω} : ContDiff ℝ r (unitaryGramMap n m) :=
  let c := contDiff_apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℂ (Fin n))
  (contDiff_pi.mpr fun i ↦ Complex.reCLM.contDiff.comp ((c i).inner ℂ (c i))).prodMk
    (contDiff_pi.mpr fun p ↦ (c p.1.1).inner ℂ (c p.1.2))
private noncomputable def unitaryGramDeriv (n m : ℕ) (v : Fin m → EuclideanSpace ℂ (Fin n)) :
    (Fin m → EuclideanSpace ℂ (Fin n)) →L[ℝ] (Fin m → ℝ) × (UpperPair m → ℂ) :=
  (ContinuousLinearMap.pi fun i ↦ Complex.reCLM.comp ((fderivInnerCLM ℂ (v i, v i)).comp
    ((ContinuousLinearMap.proj i).prod (ContinuousLinearMap.proj i)))).prod
  (ContinuousLinearMap.pi fun p ↦ (fderivInnerCLM ℂ (v p.1.1, v p.1.2)).comp
    ((ContinuousLinearMap.proj p.1.1).prod (ContinuousLinearMap.proj p.1.2)))
private theorem hasStrictFDerivAt_unitaryGramMap {n m : ℕ} (v) :
    HasStrictFDerivAt (unitaryGramMap n m) (unitaryGramDeriv n m v) v :=
  (hasStrictFDerivAt_pi'.mpr fun i ↦ Complex.reCLM.hasStrictFDerivAt.comp v
    ((hasStrictFDerivAt_apply i v).inner ℂ (hasStrictFDerivAt_apply i v))).prodMk
  (hasStrictFDerivAt_pi'.mpr fun p ↦
    (hasStrictFDerivAt_apply p.1.1 v).inner ℂ (hasStrictFDerivAt_apply p.1.2 v))
private theorem unitaryGramMap_eq_iff_orthonormal {n m : ℕ} {v} :
    unitaryGramMap n m v = (fun _ ↦ 1, 0) ↔ Orthonormal ℂ v := by
  rw [orthonormal_iff_ite, Prod.ext_iff, funext_iff, funext_iff]
  refine ⟨fun ⟨hdiag, hupp⟩ i j ↦ ?_, fun horth ↦ ⟨fun i ↦ ?_, fun p ↦ ?_⟩⟩
  · split_ifs with hij
    · subst hij; have hd : (⟪v i, v i⟫_ℂ).re = 1 := hdiag i
      rw [inner_self_eq_norm_sq_to_K] at hd ⊢
      have hd' : ‖v i‖ ^ 2 = 1 := by simpa [← Complex.ofReal_pow] using hd
      simp [show ‖v i‖ = 1 by nlinarith [norm_nonneg (v i)]]
    · rcases lt_or_gt_of_ne hij with hlt | hgt <;> [exact hupp ⟨(i, j), hlt⟩; skip]
      rw [← inner_conj_symm, show ⟪v j, v i⟫_ℂ = 0 from hupp ⟨(j, i), hgt⟩, map_zero]
  · have hi := horth i i; simp only [↓reduceIte] at hi
    change (⟪v i, v i⟫_ℂ).re = 1; rw [hi, Complex.one_re]
  · have hp := horth p.1.1 p.1.2; rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt p.2)] at hp
private theorem unitaryGramDeriv_surjective {n m : ℕ} {v} (hv : Orthonormal ℂ v) :
    Function.Surjective (unitaryGramDeriv n m v) := by
  rintro ⟨d, t⟩; let a : Fin m → EuclideanSpace ℂ (Fin n) := fun j ↦
    ((d j / 2 : ℝ) : ℂ) • v j + ∑ k : Fin m, (if h : k < j then t ⟨(k, j), h⟩ else 0) • v k
  have hinner (r s : Fin m) : ⟪v r, a s⟫_ℂ = (if r = s then ((d s / 2 : ℝ) : ℂ) else 0) +
      (if h : r < s then t ⟨(r, s), h⟩ else 0) := by
    simp only [a, inner_add_right, inner_smul_right, inner_sum, orthonormal_iff_ite.mp hv r]
    congr 1; · by_cases hrs : r = s <;> simp [hrs]
    · rw [Finset.sum_eq_single r (fun k _ hkr ↦ by simp [Ne.symm hkr])
        (fun hr ↦ absurd (Finset.mem_univ r) hr)]; simp
  refine ⟨a, Prod.ext (funext fun i ↦ ?_) (funext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)⟩
  · change (⟪v i, a i⟫_ℂ + ⟪a i, v i⟫_ℂ).re = d i
    rw [← inner_conj_symm (a i) (v i), show ⟪v i, a i⟫_ℂ = ((d i / 2 : ℝ) : ℂ) by
      simpa using hinner i i, Complex.conj_ofReal]; simp
  · change ⟪v i, a j⟫_ℂ + ⟪a i, v j⟫_ℂ = t ⟨(i, j), hij⟩
    rw [← inner_conj_symm (a i) (v j), hinner i j, hinner j i]
    simp [hij, ne_of_lt hij, (ne_of_lt hij).symm, not_lt_of_gt hij]
private theorem two_mul_card_upperPair_add (m : ℕ) :
    2 * Fintype.card (UpperPair m) + m = m ^ 2 := by
  have h := Fintype.card_congr (α := Fin m × Fin m) (β := Fin m ⊕ (UpperPair m ⊕ UpperPair m))
    { toFun pq := if hlt : pq.1 < pq.2 then .inr (.inl ⟨pq, hlt⟩) else if heq : pq.1 = pq.2 then
        .inl pq.1 else .inr (.inr ⟨(pq.2, pq.1), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)⟩)
      invFun | .inl i => (i, i) | .inr (.inl p) => p.1 | .inr (.inr p) => (p.1.2, p.1.1)
      left_inv := fun ⟨i, j⟩ ↦ by dsimp only; split_ifs with h1 h2 <;> [rfl; (subst h2; rfl); rfl]
      right_inv := by rintro (i | ⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩) <;> dsimp only
                      · simp
                      · split_ifs with h1 <;> [rfl; exact absurd h h1]
                      · split_ifs with h1 h2 <;> [exact absurd h (not_lt_of_gt h1);
                          exact absurd h2 (ne_of_gt h); rfl] }
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at h; rw [sq]; linarith
private theorem index_unitaryGramDeriv {n m : ℕ} {v} (hv : Orthonormal ℂ v) :
    (unitaryGramDeriv n m v).index = ((2 * n * m - m ^ 2 : ℕ) : ℤ) := by
  have h₁ := (unitaryGramDeriv n m v).index_of_surjective (unitaryGramDeriv_surjective hv)
  have h₂ := (unitaryGramDeriv n m v).index_eq_of_finiteDimensional
  have hdom : Module.finrank ℝ (Fin m → EuclideanSpace ℂ (Fin n)) = 2 * n * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]; ring
  have hcod : Module.finrank ℝ ((Fin m → ℝ) × (UpperPair m → ℂ)) = m ^ 2 := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Complex.finrank_real_complex]; linarith [two_mul_card_upperPair_add m]
  rw [hdom, hcod] at h₂; omega
private noncomputable def stiefelSetLevelEquiv (n m : ℕ) : Matrix.stiefelSet (Fin n) (Fin m) ℂ ≃ₜ
    {v : Fin m → EuclideanSpace ℂ (Fin n) | unitaryGramMap n m v = (fun _ ↦ 1, 0)} where
  toFun U := ⟨colVec U.1,
    unitaryGramMap_eq_iff_orthonormal.mpr (mem_stiefelSet_iff_orthonormal.mp U.2)⟩
  invFun v := ⟨Matrix.of fun i j ↦ v.1 j i, by
    rw [mem_stiefelSet_iff_orthonormal, show colVec (Matrix.of fun i j ↦ v.1 j i) = v.1 by
      ext j i; simp [colVec_apply], ← unitaryGramMap_eq_iff_orthonormal]; exact v.2⟩
  left_inv U := Subtype.ext (by ext i j; simp [colVec_apply])
  right_inv v := Subtype.ext (by ext j i; simp [colVec_apply])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [show (fun U : Matrix.stiefelSet (Fin n) (Fin m) ℂ ↦ colVec U.1) =
      fun U j ↦ WithLp.toLp 2 fun i ↦ U.1 i j by ext U j i; simp [colVec_apply]]
    exact continuous_pi fun j ↦ (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ continuous_subtype_val.matrix_elem i j)
  continuous_invFun := Continuous.subtype_mk
    (continuous_matrix fun i j ↦ (continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 _).comp ((continuous_apply j).comp continuous_subtype_val))) _
/-- Universal `C^r` charted-space structure on `Matrix.stiefelSet (Fin n) (Fin m) ℂ` via
Gram level sets. -/
theorem exists_chartedSpace_isManifold_stiefelSet (n m : ℕ) :
    ∃ cs : ChartedSpace (Fin (2 * n * m - m ^ 2) → ℝ)
        (Matrix.stiefelSet (Fin n) (Fin m) ℂ), ∀ r : ℕ∞ω,
      @IsManifold _ _ _ _ _ _ _ 𝓘(ℝ, Fin (2 * n * m - m ^ 2) → ℝ) r
        (Matrix.stiefelSet (Fin n) (Fin m) ℂ) _ cs := by
  let _ : ChartedSpace (Fin (2 * n * m - m ^ 2) → ℝ)
      {v : Fin m → EuclideanSpace ℂ (Fin n) | unitaryGramMap n m v = (fun _ ↦ 1, 0)} :=
    TauCeti.levelSetChartedSpace (fun v _ ↦ hasStrictFDerivAt_unitaryGramMap v)
      (fun _ _ ↦ ContinuousLinearMap.isFredholm_of_finiteDimensional _)
      (fun _ hv ↦ unitaryGramDeriv_surjective (unitaryGramMap_eq_iff_orthonormal.mp hv))
      (fun _ hv ↦ index_unitaryGramDeriv (unitaryGramMap_eq_iff_orthonormal.mp hv))
  refine ⟨(stiefelSetLevelEquiv n m).pullbackChartedSpace, fun r ↦ ?_⟩
  have _ : IsManifold 𝓘(ℝ, Fin (2 * n * m - m ^ 2) → ℝ) r
      {v : Fin m → EuclideanSpace ℂ (Fin n) | unitaryGramMap n m v = (fun _ ↦ 1, 0)} :=
    TauCeti.isManifold_levelSet _ _ _ _ fun _ _ ↦ contDiff_unitaryGramMap.contDiffAt
  exact (stiefelSetLevelEquiv n m).pullback_isManifold 𝓘(ℝ, Fin (2 * n * m - m ^ 2) → ℝ) r
/-- Smooth charted-space structure on `Matrix.stiefelSet (Fin n) (Fin m) ℂ`. -/
noncomputable scoped instance stiefelSetChartedSpace (n m : ℕ) :
    ChartedSpace (Fin (2 * n * m - m ^ 2) → ℝ) (Matrix.stiefelSet (Fin n) (Fin m) ℂ) :=
  (exists_chartedSpace_isManifold_stiefelSet n m).choose
/-- `Matrix.stiefelSet (Fin n) (Fin m) ℂ` is a `C^r` manifold of real dimension
`2 * n * m - m ^ 2`. -/
theorem isManifold_stiefelSet (n m : ℕ) (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, Fin (2 * n * m - m ^ 2) → ℝ) r (Matrix.stiefelSet (Fin n) (Fin m) ℂ) :=
  (exists_chartedSpace_isManifold_stiefelSet n m).choose_spec r
/-- Smooth charted-space structure on `Matrix.weightedComplexStiefelSet B (Fin m)` pulled
back along `(Matrix.weightedComplexStiefelHomeomorph hB).symm`. -/
@[expose, instance_reducible] noncomputable def weightedComplexStiefelChartedSpace
    {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) :
    ChartedSpace (Fin (2 * n * m - m ^ 2) → ℝ)
      (Matrix.weightedComplexStiefelSet B (Fin m)) :=
  (Matrix.weightedComplexStiefelHomeomorph hB).symm.pullbackChartedSpace
/-- `Matrix.weightedComplexStiefelSet B (Fin m)` is a `C^r` manifold of real dimension
`2 * n * m - m ^ 2` for `B.PosDef`. -/
theorem isManifold_weightedComplexStiefelSet {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosDef) (r : ℕ∞ω) :
    @IsManifold _ _ _ _ _ _ _ 𝓘(ℝ, Fin (2 * n * m - m ^ 2) → ℝ) r
      (Matrix.weightedComplexStiefelSet B (Fin m)) _
      (weightedComplexStiefelChartedSpace hB) := by
  let _ : ChartedSpace (Fin (2 * n * m - m ^ 2) → ℝ)
      (Matrix.stiefelSet (Fin n) (Fin m) ℂ) :=
    stiefelSetChartedSpace n m
  have _ : IsManifold 𝓘(ℝ, Fin (2 * n * m - m ^ 2) → ℝ) r
      (Matrix.stiefelSet (Fin n) (Fin m) ℂ) :=
    isManifold_stiefelSet n m r
  exact (Matrix.weightedComplexStiefelHomeomorph hB).symm.pullback_isManifold
    𝓘(ℝ, Fin (2 * n * m - m ^ 2) → ℝ) r
/-- Existence of a `C^r` smooth manifold structure on
`Matrix.weightedComplexStiefelSet B (Fin m)` for `B.PosDef`. -/
theorem exists_chartedSpace_isManifold_weightedComplexStiefelSet {n m : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (r : ℕ∞ω) :
    ∃ cs : ChartedSpace (Fin (2 * n * m - m ^ 2) → ℝ)
        (Matrix.weightedComplexStiefelSet B (Fin m)),
      @IsManifold _ _ _ _ _ _ _ 𝓘(ℝ, Fin (2 * n * m - m ^ 2) → ℝ) r
        (Matrix.weightedComplexStiefelSet B (Fin m)) _ cs :=
  ⟨weightedComplexStiefelChartedSpace hB, isManifold_weightedComplexStiefelSet hB r⟩
private structure BSpace {n : Type*} (B : Matrix n n ℂ) (hB : B.PosDef) where
  vec : EuclideanSpace ℂ n
@[ext] private theorem BSpace.ext {n : Type*} {B : Matrix n n ℂ} {hB : B.PosDef}
    {x y : BSpace B hB} (h : x.vec = y.vec) : x = y := by cases x; cases y; congr
private instance {n : Type*} {B : Matrix n n ℂ} {hB : B.PosDef} : AddCommGroup (BSpace B hB) :=
  let S := BSpace B hB; let _ : Zero S := ⟨⟨0⟩⟩; let _ : Neg S := ⟨fun x ↦ ⟨-x.vec⟩⟩
  let _ : Add S := ⟨fun x y ↦ ⟨x.vec + y.vec⟩⟩; let _ : Sub S := ⟨fun x y ↦ ⟨x.vec - y.vec⟩⟩
  let _ : SMul ℕ S := ⟨fun k x ↦ ⟨k • x.vec⟩⟩; let _ : SMul ℤ S := ⟨fun k x ↦ ⟨k • x.vec⟩⟩
  Function.Injective.addCommGroup BSpace.vec (fun _ _ ↦ BSpace.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
private instance {n : Type*} {B : Matrix n n ℂ} {hB : B.PosDef} : Module ℂ (BSpace B hB) :=
  let _ : SMul ℂ (BSpace B hB) := ⟨fun c x ↦ ⟨c • x.vec⟩⟩
  Function.Injective.module ℂ { toFun := BSpace.vec, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ BSpace.ext) fun _ _ ↦ rfl
private def bSpaceEquiv {n : Type*} (B : Matrix n n ℂ) (hB : B.PosDef) :
    BSpace B hB ≃ₗ[ℂ] EuclideanSpace ℂ n :=
  { toFun := BSpace.vec, invFun := BSpace.mk, left_inv _ := rfl, right_inv _ := rfl,
    map_add' _ _ := rfl, map_smul' _ _ := rfl }
private instance {n : Type*} [Finite n] {B : Matrix n n ℂ} {hB : B.PosDef} :
    FiniteDimensional ℂ (BSpace B hB) := (bSpaceEquiv B hB).symm.finiteDimensional
private theorem finrank_bSpace {n : Type*} [Fintype n] (B : Matrix n n ℂ) (hB : B.PosDef) :
    Module.finrank ℂ (BSpace B hB) = Fintype.card n :=
  (bSpaceEquiv B hB).finrank_eq.trans finrank_euclideanSpace
@[instance_reducible] private noncomputable def bCore {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (hB : B.PosDef) : InnerProductSpace.Core ℂ (BSpace B hB) where
  inner x y := bInner B y.vec x.vec
  conj_inner_symm x y := bInner_conj_symm_of_isHermitian hB.isHermitian x.vec y.vec
  re_inner_nonneg x := re_bInner_self_nonneg_of_posSemidef hB.posSemidef x.vec
  add_left x y z := bInner_add_right B z.vec x.vec y.vec
  smul_left x y c := bInner_smul_right B c y.vec x.vec
  definite x hx := BSpace.ext ((bInner_self_eq_zero_iff_of_posDef hB x.vec).mp hx)
private noncomputable local instance instNormedAddCommGroupBSpace {n : Type*} [Fintype n]
    [DecidableEq n] {B : Matrix n n ℂ} {hB : B.PosDef} : NormedAddCommGroup (BSpace B hB) :=
  (bCore B hB).toNormedAddCommGroup
private noncomputable local instance instInnerProductSpaceBSpace {n : Type*} [Fintype n]
    [DecidableEq n] {B : Matrix n n ℂ} {hB : B.PosDef} : InnerProductSpace ℂ (BSpace B hB) :=
  InnerProductSpace.ofCore (bCore B hB).toCore
private theorem inner_bSpace_eq {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    {hB : B.PosDef} (x y : BSpace B hB) : ⟪x, y⟫_ℂ = bInner B y.vec x.vec := rfl
private noncomputable def bLin {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (hB : B.PosDef) (A : Matrix n n ℂ) : BSpace B hB →ₗ[ℂ] BSpace B hB :=
  (bSpaceEquiv B hB).symm.toLinearMap ∘ₗ Matrix.toEuclideanLin A ∘ₗ (bSpaceEquiv B hB).toLinearMap
private theorem bLin_apply {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (hB : B.PosDef) (A : Matrix n n ℂ) (x : BSpace B hB) :
    (bLin B hB A x).vec = Matrix.toEuclideanLin A x.vec := rfl
private theorem toEuclideanLin_inv_mul_apply_eq {n : Type*} [Fintype n] [DecidableEq n]
    {L B : Matrix n n ℂ} (hB : IsUnit B) {v : EuclideanSpace ℂ n} {μ : ℂ}
    (hv : Matrix.toEuclideanLin L v = μ • Matrix.toEuclideanLin B v) :
    Matrix.toEuclideanLin (B⁻¹ * L) v = μ • v := by
  have hBinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hmul : ∀ M₁ M₂ : Matrix n n ℂ, ∀ w, Matrix.toEuclideanLin (M₁ * M₂) w =
      Matrix.toEuclideanLin M₁ (Matrix.toEuclideanLin M₂ w) :=
    fun _ _ _ ↦ by ext i; simp [toEuclideanLin_apply]
  rw [hmul, hv, map_smul, ← hmul, hBinv]; ext i; simp
private theorem adjoint_apply_of_orthonormalBasis_eigenvectors {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (T : E →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ E) (lam : ι → ℂ)
    (hb : ∀ s : ι, T (b s) = lam s • b s) (s : ι) :
    LinearMap.adjoint T (b s) = star (lam s) • b s := by
  classical
  refine ext_inner_left ℂ fun y ↦ ?_; rw [← b.sum_repr' y]
  simp_rw [sum_inner, inner_smul_left, LinearMap.adjoint_inner_right]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hb t, inner_smul_right, inner_smul_left, orthonormal_iff_ite.mp b.orthonormal t s]
  split_ifs with hts <;> [subst hts; skip] <;> simp [mul_comm]
private noncomputable def opHermPart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (u : ℂ) (T : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (2 : ℂ)⁻¹ • (u • T + star u • LinearMap.adjoint T)
private theorem isSymmetric_opHermPart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (u : ℂ) (T : E →ₗ[ℂ] E) : (opHermPart u T).IsSymmetric := fun x y ↦ by
  simp only [opHermPart, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right, map_inv₀, map_ofNat, Complex.star_def, starRingEnd_self_apply]
  ring
private theorem re_inner_opHermPart_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (u : ℂ) (T : E →ₗ[ℂ] E) (x : E) :
    RCLike.re ⟪opHermPart u T x, x⟫_ℂ = (u * ⟪x, T x⟫_ℂ).re := by
  have h : ⟪opHermPart u T x, x⟫_ℂ = (((u * ⟪x, T x⟫_ℂ).re : ℝ) : ℂ) := by
    rw [isSymmetric_opHermPart u T x x]; simp only [opHermPart, LinearMap.smul_apply,
      LinearMap.add_apply, inner_smul_right, inner_add_right, LinearMap.adjoint_inner_right,
      ← inner_conj_symm (T x) x, Complex.star_def]
    generalize ⟪x, T x⟫_ℂ = z; exact Complex.ext (by simp; ring) (by simp; ring)
  simpa using congrArg RCLike.re h
/-- Sorted enumeration of the real and imaginary parts of a finite complex tuple `lam`. -/
def IsSortedReImEnumeration {ξ : ℕ} (lam β γ : Fin ξ → ℂ) : Prop :=
  (∃ σ : Equiv.Perm (Fin ξ), β = lam ∘ σ) ∧ (∃ τ : Equiv.Perm (Fin ξ), γ = lam ∘ τ) ∧
    Monotone (fun j ↦ (β j).re) ∧ Monotone (fun j ↦ (γ j).im)
/-- Definitional unfolding of `IsSortedReImEnumeration`. -/
theorem isSortedReImEnumeration_def {ξ : ℕ} (lam β γ : Fin ξ → ℂ) :
    IsSortedReImEnumeration lam β γ ↔ (∃ σ : Equiv.Perm (Fin ξ), β = lam ∘ σ) ∧
      (∃ τ : Equiv.Perm (Fin ξ), γ = lam ∘ τ) ∧ Monotone (fun j ↦ (β j).re) ∧
      Monotone (fun j ↦ (γ j).im) := Iff.rfl
/-- Existence of sorted real-part and imaginary-part permutations of any finite complex tuple. -/
theorem exists_isSortedReImEnumeration {ξ : ℕ} (lam : Fin ξ → ℂ) :
    ∃ β γ : Fin ξ → ℂ, IsSortedReImEnumeration lam β γ :=
  ⟨lam ∘ Tuple.sort (fun s ↦ (lam s).re), lam ∘ Tuple.sort (fun s ↦ (lam s).im), ⟨_, rfl⟩,
    ⟨_, rfl⟩, Tuple.monotone_sort (fun s ↦ (lam s).re), Tuple.monotone_sort (fun s ↦ (lam s).im)⟩
private theorem cInner_coupledLaplacian_of_eig {n : ℕ} {W B : Matrix (Fin n) (Fin n) ℂ} {v μ}
    (hBv : bInner B v v = 1)
    (heig : Matrix.toEuclideanLin (coupledLaplacian W) v = μ • Matrix.toEuclideanLin B v) :
    cInner (Matrix.toEuclideanLin (coupledLaplacian W) v) v = μ := by
  rw [heig, cInner_smul_left, ← bInner_def, hBv, mul_one]
private theorem bOne_ne_zero {n : ℕ} (hn : 1 ≤ n) {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosDef) : (⟨oneVec (Fin n)⟩ : BSpace B hB) ≠ 0 := fun h0 ↦ by
  have h : oneVec (Fin n) ⟨0, hn⟩ = (0 : EuclideanSpace ℂ (Fin n)) ⟨0, hn⟩ :=
    congrArg (fun z : BSpace B hB ↦ z.vec ⟨0, hn⟩) h0
  simp [oneVec_apply] at h
private noncomputable def perpFullBasisOf {n : ℕ} (hn : 1 ≤ n) {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosDef) {e : Fin (n - 1) → EuclideanSpace ℂ (Fin n)} (hOrth : IsBOrthonormal B e)
    (hPerp : ∀ s : Fin (n - 1), bInner B (e s) (oneVec (Fin n)) = 0)
    (τ : Equiv.Perm (Fin (n - 1))) : OrthonormalBasis (Fin n) ℂ (BSpace B hB) :=
  let bOne : BSpace B hB := ⟨oneVec (Fin n)⟩; let u : BSpace B hB := ((‖bOne‖⁻¹ : ℝ) : ℂ) • bOne
  have hnorm1 : 0 < ‖bOne‖ := norm_pos_iff.mpr (bOne_ne_zero hn hB)
  have hu_vec : u.vec = ((‖bOne‖⁻¹ : ℝ) : ℂ) • oneVec (Fin n) := rfl
  have hu_norm : ‖u‖ = 1 := by rw [norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hnorm1.le), inv_mul_cancel₀ hnorm1.ne']
  let v : Fin n → BSpace B hB := fun k ↦ if hk : k.1 < n - 1 then ⟨e (τ ⟨k.1, hk⟩)⟩ else u
  have hv_orth : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun k₁ k₂ ↦ by
    obtain ⟨hO1, hO2⟩ := (isBOrthonormal_def B e).mp hOrth
    by_cases h₁ : k₁.1 < n - 1 <;> by_cases h₂ : k₂.1 < n - 1
    · simp only [v, h₁, h₂, dite_true, inner_bSpace_eq]
      by_cases hkeq : k₁ = k₂ <;> [subst hkeq; skip]
      · simp [hO1 _]
      · simp [hkeq, hO2 (τ.injective.ne fun h ↦ hkeq (Fin.ext (Fin.mk.inj h).symm))]
    · rw [ite_eq_right_iff.mpr fun h : k₁ = k₂ ↦ absurd (h ▸ h₁) h₂]
      simp [v, h₁, h₂, inner_bSpace_eq, hu_vec, bInner_smul_left,
        (bInner_oneVec_eq_zero_iff hB.isHermitian _).mpr (hPerp _)]
    · rw [ite_eq_right_iff.mpr fun h : k₁ = k₂ ↦ absurd (h.symm ▸ h₂) h₁]
      simp [v, h₁, h₂, inner_bSpace_eq, hu_vec, bInner_smul_right, hPerp]
    · have hk : k₁ = k₂ := Fin.ext (by have := k₁.2; have := k₂.2; omega)
      simp [v, h₂, hk, inner_self_eq_norm_sq_to_K, hu_norm]
  OrthonormalBasis.mk hv_orth
    ((hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [finrank_bSpace B hB])).ge)
private theorem opHermPart_diag_of_perp {n : ℕ} (hn : 1 ≤ n) {W B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosDef) (hW : W.IsSymm) {e} {lam} (he : IsPerpBOrthonormalEigenbasis W B e lam)
    (u : ℂ) : let T := bLin B hB (B⁻¹ * coupledLaplacian W)
    (∀ s : Fin (n - 1), opHermPart u T ⟨e s⟩ = ((u * lam s).re : ℂ) • ⟨e s⟩) ∧
      opHermPart u T ⟨oneVec (Fin n)⟩ = 0 := by
  obtain ⟨hOrth, hPerp, heig⟩ := (isPerpBOrthonormalEigenbasis_def W B e lam).mp he
  let bFull := perpFullBasisOf hn hB hOrth hPerp (Equiv.refl _)
  let T := bLin B hB (B⁻¹ * coupledLaplacian W); let bOne : BSpace B hB := ⟨oneVec (Fin n)⟩
  let lamFull : Fin n → ℂ := fun k ↦ if hk : k.1 < n - 1 then lam ⟨k.1, hk⟩ else 0
  have hnorm1 : 0 < ‖bOne‖ := norm_pos_iff.mpr (bOne_ne_zero hn hB)
  have hTone : T bOne = 0 := by
    apply BSpace.ext; change Matrix.toEuclideanLin (B⁻¹ * coupledLaplacian W) (oneVec (Fin n)) = 0
    have h0 : coupledLaplacian W *ᵥ (oneVec (Fin n)).ofLp = 0 := by
      ext i; simpa [Matrix.toLpLin_apply] using congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x i)
        (toEuclideanLin_coupledLaplacian_oneVec hW)
    ext i; simp [Matrix.toLpLin_apply, h0]
  have hT_v : ∀ k : Fin n, T (bFull k) = lamFull k • bFull k := fun k ↦ by
    by_cases hk : k.1 < n - 1 <;> dsimp only [lamFull] <;> split_ifs
    · rw [show bFull k = ⟨e ⟨k.1, hk⟩⟩ by simp [bFull, perpFullBasisOf, hk]]
      exact BSpace.ext (toEuclideanLin_inv_mul_apply_eq hB.isUnit (heig ⟨k.1, hk⟩))
    · rw [show bFull k = ((‖bOne‖⁻¹ : ℝ) : ℂ) • bOne by simp [bFull, perpFullBasisOf, hk, bOne],
        zero_smul, map_smul, hTone, smul_zero]
  have hadj_v := adjoint_apply_of_orthonormalBasis_eigenvectors T bFull lamFull hT_v
  have hAdjOne : LinearMap.adjoint T bOne = 0 := by
    let k : Fin n := ⟨n - 1, by omega⟩; have hbu : bOne = (‖bOne‖ : ℂ) • bFull k := by
      rw [show bFull k = ((‖bOne‖⁻¹ : ℝ) : ℂ) • bOne by simp [bFull, perpFullBasisOf, k, bOne],
        smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm1.ne', Complex.ofReal_one, one_smul]
    rw [hbu, map_smul]; have h2 := hadj_v k; dsimp only [lamFull, k] at h2
    split_ifs at h2 with hlt <;> [exact absurd hlt (lt_irrefl _); (rw [h2]; simp)]
  refine ⟨fun s ↦ ?_, ?_⟩
  · let k : Fin n := ⟨s.1, by omega⟩
    have hbk : bFull k = ⟨e s⟩ := by simp [bFull, perpFullBasisOf, k]
    have h1 := hT_v k; have h2 := hadj_v k; rw [hbk] at h1 h2; dsimp only [lamFull, k] at h1 h2
    split_ifs at h1 h2 with hlt <;> [skip; exact absurd s.2 hlt]
    change (2 : ℂ)⁻¹ • (u • T ⟨e s⟩ + star u • LinearMap.adjoint T ⟨e s⟩) = _
    rw [h1, h2, smul_smul, smul_smul, ← add_smul, smul_smul]; congr 1
    exact Complex.ext (by simp; ring) (by simp; ring)
  · change (2 : ℂ)⁻¹ • (u • T bOne + star u • LinearMap.adjoint T bOne) = 0
    rw [hTone, hAdjOne]; simp
private theorem re_inner_opHermPart_bLin {n : ℕ} {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef)
    {u : ℂ} {part : ℂ → ℝ} (hpart : ∀ z : ℂ, (u * z).re = part z) (x : EuclideanSpace ℂ (Fin n)) :
    RCLike.re ⟪opHermPart u (bLin B hB (B⁻¹ * coupledLaplacian W)) ⟨x⟩, ⟨x⟩⟫_ℂ =
      part (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x) := by
  rw [re_inner_opHermPart_eq, hpart, inner_bSpace_eq, bLin_apply, bInner_inv_mul_left hB.isUnit,
    cInner_eq_inner]
private theorem mem_bStiefelZeroMeanSet_of_inj {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosDef) {e : Fin (n - 1) → EuclideanSpace ℂ (Fin n)} (hOrth : IsBOrthonormal B e)
    (hPerp : ∀ s : Fin (n - 1), bInner B (e s) (oneVec (Fin n)) = 0) {f : Fin m → Fin (n - 1)}
    (hf : Function.Injective f) :
    (Matrix.of fun s (j : Fin m) ↦ e (f j) s) ∈ bStiefelZeroMeanSet B := by
  obtain ⟨hO1, hO2⟩ := (isBOrthonormal_def B e).mp hOrth
  have hY : ∀ j : Fin m, colVec (Matrix.of fun s k ↦ e (f k) s) j = e (f j) :=
    fun j ↦ by ext s; simp
  rw [mem_bStiefelZeroMeanSet_iff, conjTranspose_mul_mul_eq_one_iff_isBOrthonormal,
    isBOrthonormal_iff_ite, conjTranspose_mul_mulVec_one_eq_zero_iff]
  refine ⟨fun j k ↦ ?_, fun j ↦ ?_⟩
  · rw [hY j, hY k]; by_cases hjk : j = k <;> [subst hjk; skip]
    · simp [hO1]
    · simp [hjk, hO2 (hf.ne hjk)]
  · rw [hY j, bInner_oneVec_eq_zero_iff hB.isHermitian]; exact hPerp _
private theorem sum_filter_lt_eq_sum_castLE {p m : ℕ} (hm : m ≤ p) (f : Fin p → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < m), f j =
      ∑ j : Fin m, f (Fin.castLE hm j) :=
  (Finset.sum_bij (fun (j : Fin m) _ ↦ Fin.castLE hm j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩) (fun _ _ _ _ h ↦
      Fin.castLE_injective hm h)
    (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun _ _ ↦ rfl).symm
private theorem isLeast_sum_part_bStiefelZeroMeanSet {n m : ℕ} (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm) {e} {lam δ}
    (he : IsPerpBOrthonormalEigenbasis W B e lam) (u : ℂ) (part : ℂ → ℝ)
    (hpart : ∀ z : ℂ, (u * z).re = part z) (σ : Equiv.Perm (Fin (n - 1))) (hδ : δ = lam ∘ σ)
    (hmono : Monotone fun j ↦ part (δ j)) :
    IsLeast ((fun X : Matrix (Fin n) (Fin m) ℂ ↦ ∑ j : Fin m,
        part (cInner (Matrix.toEuclideanLin (coupledLaplacian W) (colVec X j)) (colVec X j))) ''
      bStiefelZeroMeanSet B) (∑ j : Fin m, part (δ (Fin.castLE hm j))) := by
  by_cases hn0 : n = 0
  · subst hn0; obtain rfl : m = 0 := by omega
    exact ⟨⟨0, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, by simp⟩,
      by rintro _ ⟨_, _, rfl⟩; simp⟩
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    obtain ⟨hOrth, hPerp, heig⟩ := (isPerpBOrthonormalEigenbasis_def W B e lam).mp he
    obtain ⟨hO1, hO2⟩ := (isBOrthonormal_def B e).mp hOrth
    let S := opHermPart u (bLin B hB (B⁻¹ * coupledLaplacian W))
    have hS : S.IsSymmetric := isSymmetric_opHermPart u _
    have hP := opHermPart_diag_of_perp hn hB hW he u; let bOne : BSpace B hB := ⟨oneVec (Fin n)⟩
    let J : Submodule ℂ (BSpace B hB) := (Submodule.span ℂ {bOne})ᗮ
    have hdimJ : Module.finrank ℂ J = n - 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {bOne})
      rw [finrank_span_singleton (bOne_ne_zero hn hB), finrank_bSpace B hB,
        Fintype.card_fin] at hsum; change 1 + Module.finrank ℂ J = n at hsum; omega
    let SJ : J →ₗ[ℂ] J := S.restrict fun x _ ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
        rw [hS x bOne, hP.2, inner_zero_right])
    have hSJ : SJ.IsSymmetric := fun x y ↦ hS x.1 y.1
    let beJ (s : Fin (n - 1)) : J := ⟨⟨e s⟩, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      ((bInner_oneVec_eq_zero_iff hB.isHermitian _).mpr (hPerp s))⟩
    have hbeJ_orth : Orthonormal ℂ beJ := orthonormal_iff_ite.mpr fun s t ↦ by
      change bInner B (e t) (e s) = if s = t then 1 else 0
      by_cases hst : s = t <;> [subst hst; skip] <;> [simp [hO1]; simp [hst, hO2 (Ne.symm hst)]]
    let bJ := OrthonormalBasis.mk hbeJ_orth
      (hbeJ_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hdimJ])).ge
    let bJ_desc := (bJ.reindex σ.symm).reindex Fin.revPerm
    have hSJ_desc (j : Fin (n - 1)) : SJ (bJ_desc j) = (part (δ j.rev) : ℂ) • bJ_desc j :=
      Subtype.ext <| by
        change S (bJ_desc j).1 = (part (δ j.rev) : ℂ) • (bJ_desc j).1
        rw [show bJ_desc j = beJ (σ j.rev) by
          simp [bJ_desc, bJ, OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk]]
        simpa [S, beJ, hpart, hδ] using hP.1 (σ j.rev)
    have hAsc : hSJ.eigenvaluesAsc hdimJ = fun j ↦ part (δ j) := by
      ext j; have heq := congrFun (hSJ.eigenvalues_eq_of_eigenbasis hdimJ bJ_desc
        (fun _ _ hij ↦ hmono (Fin.rev_le_rev.mpr hij)) hSJ_desc) j.rev
      rw [LinearMap.IsSymmetric.eigenvaluesAsc_def]; simpa [Fin.rev_rev] using heq
    let Y : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun s (j : Fin m) ↦ e (σ (Fin.castLE hm j)) s
    have hY_col : ∀ j : Fin m, colVec Y j = e (σ (Fin.castLE hm j)) := fun j ↦ by ext s; simp [Y]
    refine ⟨⟨Y, mem_bStiefelZeroMeanSet_of_inj hB hOrth hPerp
      (σ.injective.comp (Fin.castLE_injective hm)), Finset.sum_congr rfl fun j _ ↦ ?_⟩, ?_⟩
    · rw [hY_col j, cInner_coupledLaplacian_of_eig (hO1 _) (heig _)]; simp [hδ]
    · rintro _ ⟨X, hX, rfl⟩
      rw [mem_bStiefelZeroMeanSet_iff, conjTranspose_mul_mul_eq_one_iff_isBOrthonormal,
        isBOrthonormal_iff, conjTranspose_mul_mulVec_one_eq_zero_iff] at hX
      let w (j : Fin m) : J :=
        ⟨⟨colVec X j⟩, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hX.2 j)⟩
      have hw : Orthonormal ℂ w := orthonormal_iff_ite.mpr fun j k ↦ by
        change bInner B (colVec X k) (colVec X j) = if j = k then 1 else 0
        by_cases hjk : j = k <;> [subst hjk; skip] <;>
          [simp [hX.1.1]; simp [hjk, hX.1.2 (Ne.symm hjk)]]
      have hle := hSJ.sum_eigenvaluesAsc_le_sum_re_inner_apply_self hdimJ hw
      rw [Fintype.card_fin, hAsc, sum_filter_lt_eq_sum_castLE hm] at hle
      linarith [show ∑ j : Fin m, RCLike.re ⟪SJ (w j), w j⟫_ℂ = _ from
        Finset.sum_congr rfl fun j _ ↦ re_inner_opHermPart_bLin hB hpart (colVec X j)]
private theorem isGreatest_sum_part_bStiefelSet {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm) {e} {lam δ}
    (he : IsPerpBOrthonormalEigenbasis W B e lam) (u : ℂ) (part : ℂ → ℝ)
    (hpart : ∀ z : ℂ, (u * z).re = part z) (hnn_vec : ∀ x : EuclideanSpace ℂ (Fin n),
      0 ≤ part (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x))
    (σ : Equiv.Perm (Fin (n - 1))) (hδ : δ = lam ∘ σ) (hmono : Monotone fun j ↦ part (δ j)) :
    IsGreatest ((fun X : Matrix (Fin n) (Fin m) ℂ ↦ ∑ j : Fin m,
        part (cInner (Matrix.toEuclideanLin (coupledLaplacian W) (colVec X j)) (colVec X j))) ''
      Matrix.weightedComplexStiefelSet B (Fin m))
      (∑ j : Fin m, part (δ ⟨n - 1 - m + j.1, by omega⟩)) := by
  obtain ⟨hOrth, hPerp, heig⟩ := (isPerpBOrthonormalEigenbasis_def W B e lam).mp he
  obtain ⟨hO1, _⟩ := (isBOrthonormal_def B e).mp hOrth
  let S := opHermPart u (bLin B hB (B⁻¹ * coupledLaplacian W))
  have hS : S.IsSymmetric := isSymmetric_opHermPart u _
  have hP := opHermPart_diag_of_perp hn hB hW he u
  have hnn : ∀ s : Fin (n - 1), 0 ≤ part (lam s) := fun s ↦ by
    rw [← cInner_coupledLaplacian_of_eig (hO1 s) (heig s)]; exact hnn_vec (e s)
  let bFull := perpFullBasisOf hn hB hOrth hPerp (Fin.revPerm.trans σ)
  let d : Fin n → ℝ := fun k ↦ if hk : k.1 < n - 1 then part (δ (Fin.rev ⟨k.1, hk⟩)) else 0
  have hd_anti : Antitone d := fun k₁ k₂ hk ↦ by
    dsimp only [d]; by_cases h₂ : k₂.1 < n - 1
    · have h₁ : k₁.1 < n - 1 := lt_of_le_of_lt hk h₂; simp only [h₁, h₂, dite_true]
      exact hmono (Fin.rev_le_rev.mpr (Fin.mk_le_mk.mpr hk))
    · by_cases h₁ : k₁.1 < n - 1 <;> [skip; simp [h₁, h₂]]
      simp only [h₁, h₂, dite_true, dite_false]; rw [hδ]; exact hnn _
  have hS_diag : ∀ k : Fin n, S (bFull k) = (d k : ℂ) • bFull k := fun k ↦ by
    by_cases hk : k.1 < n - 1 <;> dsimp only [d] <;> split_ifs
    · rw [show bFull k = ⟨e (σ (Fin.rev ⟨k.1, hk⟩))⟩ by simp [bFull, perpFullBasisOf, hk]]
      simpa [S, hpart, hδ] using hP.1 (σ (Fin.rev ⟨k.1, hk⟩))
    · rw [show bFull k = ((‖(⟨oneVec (Fin n)⟩ : BSpace B hB)‖⁻¹ : ℝ) : ℂ) • ⟨oneVec (Fin n)⟩ by
        simp [bFull, perpFullBasisOf, hk]]
      rw [Complex.ofReal_zero, zero_smul, map_smul, hP.2, smul_zero]
  have hdimB : Module.finrank ℂ (BSpace B hB) = n :=
    (finrank_bSpace B hB).trans (Fintype.card_fin n)
  have heigS := hS.eigenvalues_eq_of_eigenbasis hdimB bFull hd_anti hS_diag
  let f : Fin m → Fin (n - 1) := fun j ↦ σ ⟨n - 1 - m + j.1, by omega⟩
  have hf : Function.Injective f := σ.injective.comp fun _ _ h ↦
    Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))
  let Y : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun s (j : Fin m) ↦ e (f j) s
  have hY_col : ∀ j : Fin m, colVec Y j = e (f j) := fun j ↦ by ext s; simp [Y]
  refine ⟨⟨Y, (mem_bStiefelZeroMeanSet_of_inj hB hOrth hPerp hf).1,
    Finset.sum_congr rfl fun j _ ↦ ?_⟩, ?_⟩
  · rw [hY_col j, cInner_coupledLaplacian_of_eig (hO1 _) (heig _)]; simp [f, hδ]
  · rintro _ ⟨X, hX, rfl⟩
    rw [Matrix.mem_weightedComplexStiefelSet_iff, conjTranspose_mul_mul_eq_one_iff_isBOrthonormal,
      isBOrthonormal_iff_ite] at hX
    let w : Fin m → BSpace B hB := fun j ↦ ⟨colVec X j⟩
    have hw : Orthonormal ℂ w := orthonormal_iff_ite.mpr fun j k ↦ by
      rw [inner_bSpace_eq, hX k j]; by_cases hjk : j = k <;> simp [hjk, Ne.symm]
    have hle := hS.sum_re_inner_apply_self_le_sum_eigenvalues hdimB hw
    have hmn : m ≤ n := by omega
    rw [Fintype.card_fin, heigS, sum_filter_lt_eq_sum_castLE hmn] at hle
    have hsum_top : ∑ j : Fin m, d (Fin.castLE hmn j) =
        ∑ j : Fin m, part (δ ⟨n - 1 - m + j.1, by omega⟩) := by
      rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [d, Fin.castLE]; split_ifs with hlt
      · congr 2; apply Fin.ext; simp only [Fin.val_rev]
        rw [Fin.revPerm_apply, Fin.val_rev]; have := j.2; omega
      · exact absurd (by rw [Fin.revPerm_apply, Fin.val_rev]; have := j.2; omega) hlt
    linarith [show ∑ j : Fin m, RCLike.re ⟪S (w j), w j⟫_ℂ = _ from
      Finset.sum_congr rfl fun j _ ↦ re_inner_opHermPart_bLin hB hpart (colVec X j)]
/-- Minimization of `\sum_{j=1}^m \mathrm{Re}(L x_j, x_j)` over `bStiefelZeroMeanSet B`. -/
theorem isLeast_sum_re_cInner_bStiefelZeroMeanSet {n m : ℕ} (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm) {e} {lam β γ}
    (he : IsPerpBOrthonormalEigenbasis W B e lam) (hsort : IsSortedReImEnumeration lam β γ) :
    IsLeast ((fun X ↦ ∑ j : Fin m, (cInner (Matrix.toEuclideanLin (coupledLaplacian W)
      (colVec X j)) (colVec X j)).re) '' bStiefelZeroMeanSet B)
      (∑ j : Fin m, (β (Fin.castLE hm j)).re) := by
  rcases hsort with ⟨⟨σ, hβ⟩, _, hβ_mono, _⟩
  exact isLeast_sum_part_bStiefelZeroMeanSet hm hB hW he 1 Complex.re (by simp) σ hβ hβ_mono
/-- Minimization of `\sum_{j=1}^m \mathrm{Im}(L x_j, x_j)` over `bStiefelZeroMeanSet B`. -/
theorem isLeast_sum_im_cInner_bStiefelZeroMeanSet {n m : ℕ} (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm) {e} {lam β γ}
    (he : IsPerpBOrthonormalEigenbasis W B e lam) (hsort : IsSortedReImEnumeration lam β γ) :
    IsLeast ((fun X ↦ ∑ j : Fin m, (cInner (Matrix.toEuclideanLin (coupledLaplacian W)
      (colVec X j)) (colVec X j)).im) '' bStiefelZeroMeanSet B)
      (∑ j : Fin m, (γ (Fin.castLE hm j)).im) := by
  rcases hsort with ⟨_, ⟨τ, hγ⟩, _, hγm⟩; exact
    isLeast_sum_part_bStiefelZeroMeanSet hm hB hW he (-Complex.I) Complex.im (by simp) τ hγ hγm
/-- `sInf` form of real-part minimization over `bStiefelZeroMeanSet B`. -/
theorem sInf_sum_re_cInner_bStiefelZeroMeanSet {n m : ℕ} (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm) {e} {lam β γ}
    (he : IsPerpBOrthonormalEigenbasis W B e lam) (hsort : IsSortedReImEnumeration lam β γ) :
    sInf ((fun X ↦ ∑ j : Fin m, (cInner (Matrix.toEuclideanLin (coupledLaplacian W)
      (colVec X j)) (colVec X j)).re) '' bStiefelZeroMeanSet B) =
      ∑ j : Fin m, (β (Fin.castLE hm j)).re :=
  (isLeast_sum_re_cInner_bStiefelZeroMeanSet hm hB hW he hsort).csInf_eq
/-- `sInf` form of imaginary-part minimization over `bStiefelZeroMeanSet B`. -/
theorem sInf_sum_im_cInner_bStiefelZeroMeanSet {n m : ℕ} (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm) {e} {lam β γ}
    (he : IsPerpBOrthonormalEigenbasis W B e lam) (hsort : IsSortedReImEnumeration lam β γ) :
    sInf ((fun X ↦ ∑ j : Fin m, (cInner (Matrix.toEuclideanLin (coupledLaplacian W)
      (colVec X j)) (colVec X j)).im) '' bStiefelZeroMeanSet B) =
      ∑ j : Fin m, (γ (Fin.castLE hm j)).im :=
  (isLeast_sum_im_cInner_bStiefelZeroMeanSet hm hB hW he hsort).csInf_eq
/-- Maximization of `\sum_{j=1}^m \mathrm{Re}(L x_j, x_j)` over
`Matrix.weightedComplexStiefelSet B (Fin m)`. -/
theorem isGreatest_sum_re_cInner_bStiefelSet {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re)
    {e} {lam β γ} (he : IsPerpBOrthonormalEigenbasis W B e lam)
    (hsort : IsSortedReImEnumeration lam β γ) :
    IsGreatest ((fun X ↦ ∑ j : Fin m, (cInner (Matrix.toEuclideanLin (coupledLaplacian W)
      (colVec X j)) (colVec X j)).re) '' Matrix.weightedComplexStiefelSet B (Fin m))
      (∑ j : Fin m, (β ⟨n - 1 - m + j.1, by omega⟩).re) := by
  rcases hsort with ⟨⟨σ, hβ⟩, _, hβ_mono, _⟩
  exact isGreatest_sum_part_bStiefelSet hn hm hB hW he 1 Complex.re (by simp)
    (re_cInner_coupledLaplacian_nonneg hW hRe) σ hβ hβ_mono
/-- Maximization of `\sum_{j=1}^m \mathrm{Im}(L x_j, x_j)` over
`Matrix.weightedComplexStiefelSet B (Fin m)`. -/
theorem isGreatest_sum_im_cInner_bStiefelSet {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm) (hIm : ∀ s j, 0 ≤ (W s j).im)
    {e} {lam β γ} (he : IsPerpBOrthonormalEigenbasis W B e lam)
    (hsort : IsSortedReImEnumeration lam β γ) :
    IsGreatest ((fun X ↦ ∑ j : Fin m, (cInner (Matrix.toEuclideanLin (coupledLaplacian W)
      (colVec X j)) (colVec X j)).im) '' Matrix.weightedComplexStiefelSet B (Fin m))
      (∑ j : Fin m, (γ ⟨n - 1 - m + j.1, by omega⟩).im) := by
  rcases hsort with ⟨_, ⟨τ, hγ⟩, _, hγ_mono⟩
  exact isGreatest_sum_part_bStiefelSet hn hm hB hW he (-Complex.I) Complex.im (by simp)
    (im_cInner_coupledLaplacian_nonneg hW hIm) τ hγ hγ_mono
/-- `sSup` form of real-part maximization over `Matrix.weightedComplexStiefelSet B (Fin m)`. -/
theorem sSup_sum_re_cInner_bStiefelSet {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re)
    {e} {lam β γ} (he : IsPerpBOrthonormalEigenbasis W B e lam)
    (hsort : IsSortedReImEnumeration lam β γ) :
    sSup ((fun X ↦ ∑ j : Fin m, (cInner (Matrix.toEuclideanLin (coupledLaplacian W)
      (colVec X j)) (colVec X j)).re) '' Matrix.weightedComplexStiefelSet B (Fin m)) =
      ∑ j : Fin m, (β ⟨n - 1 - m + j.1, by omega⟩).re :=
  (isGreatest_sum_re_cInner_bStiefelSet hn hm hB hW hRe he hsort).csSup_eq
/-- `sSup` form of imaginary-part maximization over
`Matrix.weightedComplexStiefelSet B (Fin m)`. -/
theorem sSup_sum_im_cInner_bStiefelSet {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm) (hIm : ∀ s j, 0 ≤ (W s j).im)
    {e} {lam β γ} (he : IsPerpBOrthonormalEigenbasis W B e lam)
    (hsort : IsSortedReImEnumeration lam β γ) :
    sSup ((fun X ↦ ∑ j : Fin m, (cInner (Matrix.toEuclideanLin (coupledLaplacian W)
      (colVec X j)) (colVec X j)).im) '' Matrix.weightedComplexStiefelSet B (Fin m)) =
      ∑ j : Fin m, (γ ⟨n - 1 - m + j.1, by omega⟩).im :=
  (isGreatest_sum_im_cInner_bStiefelSet hn hm hB hW hIm he hsort).csSup_eq
/-- `HasCompleteBOrthonormalEigenbasis` formulation of the min/max Rayleigh trace bounds. -/
theorem exists_sorted_eigenvalues_min_max_of_hasCompleteBOrthonormalEigenbasis {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ≤ n - 1) {W B : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsSymm)
    (hRe : ∀ s j, 0 ≤ (W s j).re) (hIm : ∀ s j, 0 ≤ (W s j).im)
    (hEig : HasCompleteBOrthonormalEigenbasis (coupledLaplacian W) B) :
    let L := Matrix.toEuclideanLin (coupledLaplacian W)
    ∃ (e : Fin (n - 1) → EuclideanSpace ℂ (Fin n)) (lam β γ : Fin (n - 1) → ℂ),
      IsPerpBOrthonormalEigenbasis W B e lam ∧ IsSortedReImEnumeration lam β γ ∧
      IsLeast ((fun X ↦ ∑ j : Fin m, (cInner (L (colVec X j)) (colVec X j)).re) ''
        bStiefelZeroMeanSet B) (∑ j : Fin m, (β (Fin.castLE hm j)).re) ∧
      IsLeast ((fun X ↦ ∑ j : Fin m, (cInner (L (colVec X j)) (colVec X j)).im) ''
        bStiefelZeroMeanSet B) (∑ j : Fin m, (γ (Fin.castLE hm j)).im) ∧
      IsGreatest ((fun X ↦ ∑ j : Fin m, (cInner (L (colVec X j)) (colVec X j)).re) ''
        Matrix.weightedComplexStiefelSet B (Fin m))
        (∑ j : Fin m, (β ⟨n - 1 - m + j.1, by omega⟩).re) ∧
      IsGreatest ((fun X ↦ ∑ j : Fin m, (cInner (L (colVec X j)) (colVec X j)).im) ''
        Matrix.weightedComplexStiefelSet B (Fin m))
        (∑ j : Fin m, (γ ⟨n - 1 - m + j.1, by omega⟩).im) := by
  obtain ⟨e₀, lam₀, hC⟩ := (hasCompleteBOrthonormalEigenbasis_def _ _).mp hEig
  have hB : B.PosDef :=
    posDef_of_isBOrthonormal_basis ((isCompleteBOrthonormalEigenbasis_def _ _ e₀ lam₀).mp hC).1
  obtain ⟨e, lam, he⟩ := exists_perp_bOrthonormalEigenbasis hn hW hEig
  obtain ⟨β, γ, hsort⟩ := exists_isSortedReImEnumeration lam
  exact ⟨e, lam, β, γ, he, hsort, isLeast_sum_re_cInner_bStiefelZeroMeanSet hm hB hW he hsort,
    isLeast_sum_im_cInner_bStiefelZeroMeanSet hm hB hW he hsort,
    isGreatest_sum_re_cInner_bStiefelSet hn hm hB hW hRe he hsort,
    isGreatest_sum_im_cInner_bStiefelSet hn hm hB hW hIm he hsort⟩
/-- Global minimization of `\left|\sum_{j=1}^m (L x_j, x_j)_{\mathbb{C}^n}\right|` over the
zero-mean `B`-Stiefel set under bijective real/imaginary index matching on `{1, …, m}`. -/
theorem isLeast_norm_sum_cInner_bStiefelZeroMeanSet {n m : ℕ} (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm)
    (hRe : ∀ s j, 0 ≤ (W s j).re) (hIm : ∀ s j, 0 ≤ (W s j).im) {e} {lam β γ}
    (he : IsPerpBOrthonormalEigenbasis W B e lam) (hsort : IsSortedReImEnumeration lam β γ)
    (hperm : (∃ σ : Equiv.Perm (Fin m), ∀ j,
        (β (Fin.castLE hm j)).re = (lam (Fin.castLE hm (σ j))).re) ∧
      ∃ τ : Equiv.Perm (Fin m), ∀ j, (γ (Fin.castLE hm j)).im = (lam (Fin.castLE hm (τ j))).im) :
    IsLeast ((fun X ↦ ‖∑ j : Fin m, cInner (Matrix.toEuclideanLin (coupledLaplacian W)
      (colVec X j)) (colVec X j)‖) '' bStiefelZeroMeanSet B)
      ‖∑ j : Fin m, lam (Fin.castLE hm j)‖ := by
  obtain ⟨hOrth, hPerp, heig⟩ := (isPerpBOrthonormalEigenbasis_def W B e lam).mp he
  obtain ⟨hO1, _⟩ := (isBOrthonormal_def B e).mp hOrth
  let L := Matrix.toEuclideanLin (coupledLaplacian W)
  let Y : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun s (j : Fin m) ↦ e (Fin.castLE hm j) s
  have hY_col : ∀ j : Fin m, colVec Y j = e (Fin.castLE hm j) := fun j ↦ by ext s; simp [Y]
  have hY_val : ∑ j : Fin m, cInner (L (colVec Y j)) (colVec Y j) =
      ∑ j : Fin m, lam (Fin.castLE hm j) := Finset.sum_congr rfl fun j _ ↦ by
    rw [hY_col j]; exact cInner_coupledLaplacian_of_eig (hO1 _) (heig _)
  refine ⟨⟨Y, mem_bStiefelZeroMeanSet_of_inj hB hOrth hPerp (Fin.castLE_injective hm),
    congrArg norm hY_val⟩, ?_⟩
  rintro _ ⟨X, hX, rfl⟩; rcases hperm with ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
  let zX : ℂ := ∑ j : Fin m, cInner (L (colVec X j)) (colVec X j)
  let zE : ℂ := ∑ j : Fin m, lam (Fin.castLE hm j)
  have hre_min := (isLeast_sum_re_cInner_bStiefelZeroMeanSet hm hB hW he hsort).2 ⟨X, hX, rfl⟩
  have him_min := (isLeast_sum_im_cInner_bStiefelZeroMeanSet hm hB hW he hsort).2 ⟨X, hX, rfl⟩
  have hre_eq : ∑ j : Fin m, (β (Fin.castLE hm j)).re = zE.re := by
    simp_rw [hσ]; simpa [zE, Complex.re_sum] using Fintype.sum_equiv σ
      (fun j ↦ (lam (Fin.castLE hm (σ j))).re) (fun j ↦ (lam (Fin.castLE hm j)).re) fun _ ↦ rfl
  have him_eq : ∑ j : Fin m, (γ (Fin.castLE hm j)).im = zE.im := by
    simp_rw [hτ]; simpa [zE, Complex.im_sum] using Fintype.sum_equiv τ
      (fun j ↦ (lam (Fin.castLE hm (τ j))).im) (fun j ↦ (lam (Fin.castLE hm j)).im) fun _ ↦ rfl
  have hre_nn : 0 ≤ zE.re := by
    rw [show zE = _ from hY_val.symm, Complex.re_sum]
    exact Finset.sum_nonneg fun j _ ↦ re_cInner_coupledLaplacian_nonneg hW hRe (colVec Y j)
  have him_nn : 0 ≤ zE.im := by
    rw [show zE = _ from hY_val.symm, Complex.im_sum]
    exact Finset.sum_nonneg fun j _ ↦ im_cInner_coupledLaplacian_nonneg hW hIm (colVec Y j)
  have hre_le : zE.re ≤ zX.re := by simpa [zX, L, Complex.re_sum, hre_eq] using hre_min
  have him_le : zE.im ≤ zX.im := by simpa [zX, L, Complex.im_sum, him_eq] using him_min
  change ‖zE‖ ≤ ‖zX‖; rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply,
    Complex.normSq_apply]; exact Real.sqrt_le_sqrt (by nlinarith)
/-- `sInf` form of the complex trace modulus minimization over `bStiefelZeroMeanSet B`. -/
theorem sInf_norm_sum_cInner_bStiefelZeroMeanSet {n m : ℕ} (hm : m ≤ n - 1)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef) (hW : W.IsSymm)
    (hRe : ∀ s j, 0 ≤ (W s j).re) (hIm : ∀ s j, 0 ≤ (W s j).im) {e} {lam β γ}
    (he : IsPerpBOrthonormalEigenbasis W B e lam) (hsort : IsSortedReImEnumeration lam β γ)
    (hperm : (∃ σ : Equiv.Perm (Fin m), ∀ j,
        (β (Fin.castLE hm j)).re = (lam (Fin.castLE hm (σ j))).re) ∧
      ∃ τ : Equiv.Perm (Fin m), ∀ j, (γ (Fin.castLE hm j)).im = (lam (Fin.castLE hm (τ j))).im) :
    sInf ((fun X ↦ ‖∑ j : Fin m, cInner (Matrix.toEuclideanLin (coupledLaplacian W)
      (colVec X j)) (colVec X j)‖) '' bStiefelZeroMeanSet B) =
      ‖∑ j : Fin m, lam (Fin.castLE hm j)‖ :=
  (isLeast_norm_sum_cInner_bStiefelZeroMeanSet hm hB hW hRe hIm he hsort hperm).csInf_eq
/-- Connected `4 × 4` symmetric nonnegative-weight counterexample (`m = 2`, `B = 1`) showing
non-bijective pointwise eigenvalue index matching fails to control the trace modulus minimum
without bijectivity on `Fin m`. -/
theorem lemma2_non_bijective_counterexample :
    let hm : (2 : ℕ) ≤ 4 - 1 := by decide
    ∃ (W : Matrix (Fin 4) (Fin 4) ℂ) (e : Fin 3 → EuclideanSpace ℂ (Fin 4))
      (lam β γ : Fin 3 → ℂ) (X : Matrix (Fin 4) (Fin 2) ℂ),
      W.IsSymm ∧ (∀ s j, 0 ≤ (W s j).re) ∧ (∀ s j, 0 ≤ (W s j).im) ∧
      (supportGraph W).Connected ∧ (∀ s, coupledDegree W s s ≠ 0) ∧
      (1 : Matrix (Fin 4) (Fin 4) ℂ).PosDef ∧
      HasCompleteBOrthonormalEigenbasis (coupledLaplacian W) 1 ∧
      IsPerpBOrthonormalEigenbasis W 1 e lam ∧ (‖lam 0‖ ≤ ‖lam 1‖ ∧ ‖lam 1‖ ≤ ‖lam 2‖) ∧
      IsSortedReImEnumeration lam β γ ∧
      (∀ j : Fin 2, (∃ p : Fin 2, (β (Fin.castLE hm j)).re = (lam (Fin.castLE hm p)).re) ∧
        (∃ q : Fin 2, (γ (Fin.castLE hm j)).im = (lam (Fin.castLE hm q)).im)) ∧
      X ∈ bStiefelZeroMeanSet 1 ∧
      ‖∑ j : Fin 2, cInner (Matrix.toEuclideanLin (coupledLaplacian W) (colVec X j))
          (colVec X j)‖ < ‖∑ j : Fin 2, lam (Fin.castLE hm j)‖ := by
  dsimp only; let hm : (2 : ℕ) ≤ 4 - 1 := Nat.le_succ 2; let I := Complex.I
  let W : Matrix (Fin 4) (Fin 4) ℂ :=
    ![![0, I / 2, (1 + I) / 2, 1 / 2], ![I / 2, 0, 1 / 2, (1 + I) / 2],
      ![(1 + I) / 2, 1 / 2, 0, I / 2], ![1 / 2, (1 + I) / 2, I / 2, 0]]
  let e : Fin 3 → EuclideanSpace ℂ (Fin 4) :=
    ![WithLp.toLp 2 ![1 / 2, -1 / 2, 1 / 2, -1 / 2],
      WithLp.toLp 2 ![1 / 2, -1 / 2, -1 / 2, 1 / 2],
      WithLp.toLp 2 ![1 / 2, 1 / 2, -1 / 2, -1 / 2]]
  let lam : Fin 3 → ℂ := ![1 + I, 1 + 2 * I, 2 + I]; let β : Fin 3 → ℂ := lam
  let γ : Fin 3 → ℂ := ![1 + I, 2 + I, 1 + 2 * I]
  let X : Matrix (Fin 4) (Fin 2) ℂ :=
    ![![1 / 2, 7 / 10], ![-1 / 2, 1 / 10], ![1 / 2, -7 / 10], ![-1 / 2, -1 / 10]]
  have hWsymm : W.IsSymm := by ext s j; fin_cases s <;> fin_cases j <;> rfl
  have hRe : ∀ s j, 0 ≤ (W s j).re := fun s j ↦ by fin_cases s <;> fin_cases j <;> simp [W, I]
  have hIm : ∀ s j, 0 ≤ (W s j).im := fun s j ↦ by fin_cases s <;> fin_cases j <;> simp [W, I]
  have hConn : (supportGraph W).Connected := ⟨fun u v ↦ by
    by_cases huv : u = v <;> [exact huv ▸ .rfl; skip]
    refine SimpleGraph.Adj.reachable ((supportGraph_adj_of_isSymm hWsymm u v).mpr ⟨huv, ?_⟩)
    fin_cases u <;> fin_cases v <;> simp at huv
    all_goals intro h0; have hc := congrArg (fun z : ℂ ↦ z.re + z.im) h0; simp [W, I] at hc⟩
  have hDeg : ∀ s : Fin 4, coupledDegree W s s ≠ 0 := fun s h0 ↦ by
    rw [coupledDegree_apply_same] at h0; have hr := congrArg Complex.re h0
    fin_cases s <;> simp [W, I, Fin.sum_univ_four] at hr
  have he_orth : ∀ s t : Fin 3, bInner 1 (e s) (e t) = if s = t then 1 else 0 := fun s t ↦ by
    rw [bInner_def, cInner_def]; fin_cases s <;> fin_cases t <;>
      simp [e, Fin.sum_univ_four, map_ofNat] <;> ring
  have he_one : ∀ s : Fin 3, bInner 1 (e s) (oneVec (Fin 4)) = 0 := fun s ↦ by
    rw [bInner_def, cInner_def]; fin_cases s <;> simp [e, Fin.sum_univ_four] <;> ring
  have he_eig : ∀ s : Fin 3, Matrix.toEuclideanLin (coupledLaplacian W) (e s) =
      lam s • Matrix.toEuclideanLin 1 (e s) := fun s ↦ PiLp.ext fun i ↦ by
    rw [PiLp.smul_apply, toEuclideanLin_apply, toEuclideanLin_apply]
    simp only [coupledLaplacian_def, coupledDegree_def, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Fin.sum_univ_four]
    fin_cases s <;> fin_cases i <;> simp [W, e, lam, I] <;> ring
  have he_perp : IsPerpBOrthonormalEigenbasis W 1 e lam := (isPerpBOrthonormalEigenbasis_def W 1 e
    lam).mpr ⟨(isBOrthonormal_iff_ite 1 e).mpr he_orth, he_one, he_eig⟩
  let eFull (k : Fin 4) := if hk : k.1 < 3 then e ⟨k.1, hk⟩ else (1 / 2 : ℂ) • oneVec (Fin 4)
  let lamFull (k : Fin 4) : ℂ := if hk : k.1 < 3 then lam ⟨k.1, hk⟩ else 0
  have hTraceX : ∑ j : Fin 2, cInner (Matrix.toEuclideanLin (coupledLaplacian W) (colVec X j))
      (colVec X j) = (66 / 25 : ℂ) + (59 / 25 : ℂ) * I := by
    simp only [Fin.sum_univ_two, cInner_def, toEuclideanLin_apply, colVec_apply,
      coupledLaplacian_def, coupledDegree_def, Matrix.sub_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    apply Complex.ext <;> simp [W, X, I, map_ofNat] <;> norm_num
  have hTraceLam : ∑ j : Fin 2, lam (Fin.castLE hm j) = (2 : ℂ) + 3 * I := by
    rw [Fin.sum_univ_two, show Fin.castLE hm 0 = 0 from rfl, show Fin.castLE hm 1 = 1 from rfl]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine ⟨W, e, lam, β, γ, X, hWsymm, hRe, hIm, hConn, hDeg, Matrix.PosDef.one, ?_, he_perp,
    ?_, ?_, fun j ↦ ?_, ?_, ?_⟩
  · refine (hasCompleteBOrthonormalEigenbasis_def _ _).mpr ⟨eFull, lamFull,
      IsCompleteBOrthonormalEigenbasis.mk_of_isBOrthonormal
        ((isBOrthonormal_iff_ite 1 eFull).mpr fun s t ↦ ?_) fun s ↦ ?_⟩
    · rw [bInner_def, cInner_def]; fin_cases s <;> fin_cases t <;>
        simp [eFull, e, Fin.sum_univ_four, map_ofNat] <;> ring
    · fin_cases s <;> [exact he_eig 0; exact he_eig 1; exact he_eig 2;
        simp [eFull, lamFull, map_smul, toEuclideanLin_coupledLaplacian_oneVec hWsymm]]
  · simp only [lam, I, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.norm_def, Complex.normSq_apply]
    exact ⟨Real.sqrt_le_sqrt (by simp; norm_num), Real.sqrt_le_sqrt (by simp; norm_num)⟩
  · refine ⟨⟨Equiv.refl _, rfl⟩, ⟨Equiv.swap 1 2, ?_⟩,
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [β, lam, I] at hab ⊢,
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [γ, I] at hab ⊢⟩
    ext k; fin_cases k <;> simp [γ, lam, Equiv.swap_apply_def]
  · fin_cases j <;> exact ⟨⟨0, by simp [β, lam, I]⟩, ⟨0, by simp [γ, lam, I]⟩⟩
  · rw [mem_bStiefelZeroMeanSet_iff, Matrix.mul_one]; refine ⟨?_, ?_⟩
    · ext j k; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
      fin_cases j <;> fin_cases k <;> apply Complex.ext <;> simp [X] <;> norm_num
    · ext j; simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_four]
      fin_cases j <;> apply Complex.ext <;> simp [X] <;> norm_num
  · rw [hTraceX, hTraceLam]; simp only [Complex.norm_def, Complex.normSq_apply]
    exact Real.sqrt_lt_sqrt (by simp [I]; norm_num) (by simp [I]; norm_num)

/-- Unconditional non-degenerate joint-hypothesis witness (`n = 3`, `m = 2`) for component-wise
Rayleigh trace optimization and bijectively-matched trace modulus minimization with non-Hermitian
symmetric weights `W` and non-scalar Hermitian positive definite `B = \mathrm{diag}(1, 2, 1)`. -/
theorem rayleighOptimization_nonHermitian_witness :
    let hm : (2 : ℕ) ≤ 3 - 1 := by decide
    let W : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun s j : Fin 3 ↦ if s = j then 0 else (1 + Complex.I)
    let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 2, 1]
    let L := Matrix.toEuclideanLin (coupledLaplacian W)
    W.IsSymm ∧ (∀ s j, 0 ≤ (W s j).re) ∧ (∀ s j, 0 ≤ (W s j).im) ∧
    (supportGraph W).Connected ∧ ¬ (coupledLaplacian W).IsHermitian ∧
    B.PosDef ∧ (∀ c : ℂ, B ≠ c • 1) ∧
    HasCompleteBOrthonormalEigenbasis (coupledLaplacian W) B ∧
    ∃ (e : Fin 2 → EuclideanSpace ℂ (Fin 3)) (lam β γ : Fin 2 → ℂ),
      IsPerpBOrthonormalEigenbasis W B e lam ∧
      IsSortedReImEnumeration lam β γ ∧
      ((∃ σ : Equiv.Perm (Fin 2), ∀ j,
          (β (Fin.castLE hm j)).re = (lam (Fin.castLE hm (σ j))).re) ∧
        ∃ τ : Equiv.Perm (Fin 2), ∀ j,
          (γ (Fin.castLE hm j)).im = (lam (Fin.castLE hm (τ j))).im) ∧
      IsLeast ((fun X ↦ ∑ j : Fin 2, (cInner (L (colVec X j)) (colVec X j)).re) ''
        bStiefelZeroMeanSet B) (∑ j : Fin 2, (β (Fin.castLE hm j)).re) ∧
      IsLeast ((fun X ↦ ∑ j : Fin 2, (cInner (L (colVec X j)) (colVec X j)).im) ''
        bStiefelZeroMeanSet B) (∑ j : Fin 2, (γ (Fin.castLE hm j)).im) ∧
      IsGreatest ((fun X ↦ ∑ j : Fin 2, (cInner (L (colVec X j)) (colVec X j)).re) ''
        Matrix.weightedComplexStiefelSet B (Fin 2))
        (∑ j : Fin 2, (β ⟨3 - 1 - 2 + j.1, by omega⟩).re) ∧
      IsGreatest ((fun X ↦ ∑ j : Fin 2, (cInner (L (colVec X j)) (colVec X j)).im) ''
        Matrix.weightedComplexStiefelSet B (Fin 2))
        (∑ j : Fin 2, (γ ⟨3 - 1 - 2 + j.1, by omega⟩).im) ∧
      IsLeast ((fun X ↦ ‖∑ j : Fin 2, cInner (L (colVec X j)) (colVec X j)‖) ''
        bStiefelZeroMeanSet B) ‖∑ j : Fin 2, lam (Fin.castLE hm j)‖ := by
  dsimp only
  let hm : (2 : ℕ) ≤ 3 - 1 := by decide
  let W : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun s j : Fin 3 ↦ if s = j then 0 else (1 + Complex.I)
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 2, 1]
  have hWsymm : W.IsSymm := by ext s j; simp [W, eq_comm]
  have hRe : ∀ s j, 0 ≤ (W s j).re := fun s j ↦ by
    simp only [W, Matrix.of_apply]; split_ifs <;> norm_num
  have hIm : ∀ s j, 0 ≤ (W s j).im := fun s j ↦ by
    simp only [W, Matrix.of_apply]; split_ifs <;> norm_num
  have hConn : (supportGraph W).Connected := ⟨fun u v ↦ by
    by_cases huv : u = v
    · exact huv ▸ .rfl
    · refine SimpleGraph.Adj.reachable ((supportGraph_adj_of_isSymm hWsymm u v).mpr ⟨huv, ?_⟩)
      simp only [W, Matrix.of_apply, huv, ↓reduceIte]
      intro h0; have hc := congrArg Complex.re h0; norm_num at hc⟩
  have hnotHerm : ¬ (coupledLaplacian W).IsHermitian := fun hH ↦ by
    have h01 := congrFun (congrFun hH 0) 1
    have hne : (0 : Fin 3) ≠ 1 := by decide
    rw [Matrix.conjTranspose_apply, coupledLaplacian_apply_ne _ hne,
      coupledLaplacian_apply_ne _ hne.symm] at h01
    have him := congrArg Complex.im h01
    simp [W, hne, hne.symm] at him
    norm_num at him
  have hBpos : B.PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [B]
  have hBnonscalar : ∀ c : ℂ, B ≠ c • 1 := fun c hc ↦ by
    have h0 := congrFun (congrFun hc 0) 0
    have h1 := congrFun (congrFun hc 1) 1
    simp [B] at h0 h1
    norm_num [← h0] at h1
  let W₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun s j : Fin 3 ↦ if s = j then 0 else 1
  let L₀ : Matrix (Fin 3) (Fin 3) ℂ := coupledLaplacian W₀
  have hW_eq : W = (1 + Complex.I) • W₀ := by
    ext s j; simp only [W, W₀, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
  have hL_eq : coupledLaplacian W = (1 + Complex.I) • L₀ := by
    ext s j; by_cases hsj : s = j
    · subst hsj
      simp [L₀, coupledLaplacian_def, coupledDegree_def, hW_eq, ← Finset.mul_sum, mul_sub]
    · simp [L₀, coupledLaplacian_def, coupledDegree_def, hW_eq, hsj]
  have hL₀_herm : L₀.IsHermitian := by
    ext s j; by_cases hsj : s = j
    · subst hsj; simp [L₀, W₀, coupledLaplacian_def, coupledDegree_def]
    · simp [L₀, W₀, coupledLaplacian_def, coupledDegree_def, hsj, eq_comm]
  have hBNorm : IsBNormal B (B⁻¹ * coupledLaplacian W) := by
    rw [isBNormal_inv_mul_iff hBpos.isHermitian hBpos.isUnit, hL_eq, Matrix.conjTranspose_smul,
      hL₀_herm.eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul, mul_comm]
  have hEig : HasCompleteBOrthonormalEigenbasis (coupledLaplacian W) B :=
    (hasCompleteBOrthonormalEigenbasis_iff (coupledLaplacian W) hBpos.isUnit).mpr ⟨hBpos, hBNorm⟩
  obtain ⟨e, lam, he⟩ := exists_perp_bOrthonormalEigenbasis (n := 3) (by decide) hWsymm hEig
  obtain ⟨hOrth, _, heig⟩ := (isPerpBOrthonormalEigenbasis_def W B e lam).mp he
  obtain ⟨hO1, _⟩ := (isBOrthonormal_def B e).mp hOrth
  have hlam_re_im : ∀ s : Fin 2, (lam s).im = (lam s).re := fun s ↦ by
    have hval := cInner_coupledLaplacian_of_eig (hO1 s) (heig s)
    have hlin : Matrix.toEuclideanLin (coupledLaplacian W) (e s) =
        (1 + Complex.I) • Matrix.toEuclideanLin L₀ (e s) := by
      ext i; simp [hL_eq, toEuclideanLin_apply, Finset.mul_sum]
    rw [hlin, cInner_smul_left] at hval
    set r : ℂ := cInner (Matrix.toEuclideanLin L₀ (e s)) (e s)
    have hr_im : r.im = 0 := Complex.conj_eq_iff_im.mp
      (by simpa [r, bInner_def] using bInner_conj_symm_of_isHermitian hL₀_herm (e s) (e s))
    rw [← hval]
    simp [hr_im]
  let σ : Equiv.Perm (Fin 2) := Tuple.sort (fun s ↦ (lam s).re)
  let β : Fin 2 → ℂ := lam ∘ σ
  have hsort : IsSortedReImEnumeration lam β β :=
    ⟨⟨σ, rfl⟩, ⟨σ, rfl⟩, Tuple.monotone_sort (fun s ↦ (lam s).re), fun i j hij ↦ by
      simpa [β, hlam_re_im] using Tuple.monotone_sort (fun s ↦ (lam s).re) hij⟩
  have hperm : (∃ σ' : Equiv.Perm (Fin 2), ∀ j,
      (β (Fin.castLE hm j)).re = (lam (Fin.castLE hm (σ' j))).re) ∧
    ∃ τ' : Equiv.Perm (Fin 2), ∀ j,
      (β (Fin.castLE hm j)).im = (lam (Fin.castLE hm (τ' j))).im :=
    ⟨⟨σ, fun j ↦ rfl⟩, ⟨σ, fun j ↦ by simp [β, hlam_re_im]⟩⟩
  exact ⟨hWsymm, hRe, hIm, hConn, hnotHerm, hBpos, hBnonscalar, hEig, e, lam, β, β, he, hsort,
    hperm, isLeast_sum_re_cInner_bStiefelZeroMeanSet hm hBpos hWsymm he hsort,
    isLeast_sum_im_cInner_bStiefelZeroMeanSet hm hBpos hWsymm he hsort,
    isGreatest_sum_re_cInner_bStiefelSet (by decide) hm hBpos hWsymm hRe he hsort,
    isGreatest_sum_im_cInner_bStiefelSet (by decide) hm hBpos hWsymm hIm he hsort,
    isLeast_norm_sum_cInner_bStiefelZeroMeanSet hm hBpos hWsymm hRe hIm he hsort hperm⟩

end Papers.arxiv_2510_26631
