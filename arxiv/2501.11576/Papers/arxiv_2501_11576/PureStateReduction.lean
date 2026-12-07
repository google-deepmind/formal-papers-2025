module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Renfeng Peng, Bin Gao, Xin
   Wang, "Riemannian Optimization for Holevo Capacity", arXiv:2501.11576 (v1),
   https://arxiv.org/abs/2501.11576. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11576.QuantumChannels
public import Papers.arxiv_2501_11576.ProductManifold

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Pure-State Carathéodory Reduction and Holevo Cost Attainment

Reformulation of Holevo capacity evaluation as minimization of the Holevo cost function
$f_{\mathcal{N}}(m)$ over the product manifold
$\mathcal{M}_{d_A^2 + 1} = \Delta_+^{d_A^2 - 1} \times (\mathrm{S}^{d_A - 1})^{d_A^2}$:

1. **Holevo cost function (`holevoCost`)**: negated Holevo information
   $f_{\mathcal{N}}(m) = \sum_i p_i H(\mathcal{N}(|\psi_i\rangle\langle\psi_i|))
   - H(\mathcal{N}(\sum_i p_i |\psi_i\rangle\langle\psi_i|))$ on `HolevoManifold n N`,
   together with `holevoCost_def`, `neg_holevoCost_nonneg`, and `neg_holevoCost_le_holevoChi`.
2. **Spectral pure-state splitting (`exists_pure_ensemble_ge`)**: decomposing each mixed state in a
   finite ensemble along an orthonormal eigenbasis yields a pure-state ensemble with at least as
   large Holevo information.
3. **Carathéodory cardinality reduction (`exists_pure_ensemble_card_le_sq`)**: reducing any finite
   pure-state ensemble on a $d_A$-dimensional input Hilbert space to at most $d_A^2$ pure states
   without decreasing the Holevo information (Schumacher–Westmoreland).
4. **Positive-weight padding (`exists_holevoSearchSpace_ge`)**: embedding any pure-state ensemble
   of cardinality $1 \le r \le d_A^2$ into the open-simplex product manifold
   `HolevoSearchSpace n` (`HolevoManifold n (Fintype.card n ^ 2)`).
5. **Exact attainment (`exists_isMinOn_holevoCost`, `holevoChi_eq_neg_sInf_holevoCost`)**: proving
   $\chi(\Phi) = -\min_{m \in \mathcal{M}_{d_A^2 + 1}} f_{\Phi}(m)$ via compactness of the closed
   simplex and complex unit spheres and continuity of von Neumann entropy.

## Main declarations

- `Papers.arxiv_2501_11576.holevoCost`, `Papers.arxiv_2501_11576.holevoCost_def`,
  `Papers.arxiv_2501_11576.neg_holevoCost_nonneg`,
  `Papers.arxiv_2501_11576.neg_holevoCost_le_holevoChi`.
- `Papers.arxiv_2501_11576.exists_pure_ensemble_ge`.
- `Papers.arxiv_2501_11576.exists_pure_ensemble_card_le_sq`.
- `Papers.arxiv_2501_11576.exists_holevoSearchSpace_ge`.
- `Papers.arxiv_2501_11576.exists_isMinOn_holevoCost`,
  `Papers.arxiv_2501_11576.holevoChi_eq_neg_sInf_holevoCost`.

## Source correspondence

- `arxiv_v1.tex` (`arXiv:2501.11576v1`), Section III, lines 96–108:
  - Holevo cost function $f_{\mathcal{N}}(m)$ (line 107): `holevoCost`, `holevoCost_def`.
  - Pure-state cardinality reduction to $d_A^2$ states (Schumacher–Westmoreland, line 96):
    `exists_pure_ensemble_ge`, `exists_pure_ensemble_card_le_sq`, `exists_holevoSearchSpace_ge`.
  - Manifold minimization formulation (Eq. (3), line 98):
    `exists_isMinOn_holevoCost`, `holevoChi_eq_neg_sInf_holevoCost`.

-/

public section

namespace Papers.arxiv_2501_11576

noncomputable section

open Filter Matrix QuantumInformation Topology
open scoped CStarAlgebra ComplexOrder MatrixOrder

private lemma map_real_smul {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) (r : ℝ) (x : CStarMatrix n n ℂ) :
    Φ (r • x) = r • Φ x := by
  rw [← algebraMap_smul ℂ r x, map_smul, algebraMap_smul]

/-! ### 1. Holevo cost function on `HolevoManifold` -/

section HolevoCost

/-- The Holevo cost function
$f_{\Phi}(m) = \sum_i p_i H(\Phi(|\psi_i\rangle\langle\psi_i|))
- H(\Phi(\sum_i p_i |\psi_i\rangle\langle\psi_i|)) = -\chi(\{p_i, |\psi_i\rangle\langle\psi_i|\})$
evaluated at a point `m : HolevoManifold n N`. -/
def holevoCost {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) : ℝ :=
  -holevoChiEnsemble Φ m.1.1 (fun i ↦ (m.2 i).toDensityMatrix)

/-- Explicit entropy-difference formula for `holevoCost`. -/
theorem holevoCost_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    holevoCost Φ m =
      (∑ i, m.1.1 i * entropy2 (Φ ((m.2 i).toDensityMatrix))) -
        entropy2 (Φ (∑ i, m.1.1 i • (m.2 i).toDensityMatrix)) := by
  rw [holevoCost, holevoChiEnsemble_def, neg_sub]
  congr 2
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (map_real_smul Φ (m.1.1 i) (m.2 i).toDensityMatrix).symm

/-- Nonnegativity of the negated Holevo cost: `0 ≤ -holevoCost Φ m`. -/
theorem neg_holevoCost_nonneg {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    0 ≤ -holevoCost Φ m := by
  rw [holevoCost, neg_neg]
  exact holevoChiEnsemble_nonneg Φ (fun i ↦ m.1.nonneg i) m.1.sum_eq_one
    (fun i ↦ (m.2 i).isDensityMatrix_toDensityMatrix)

/-- Upper bound `-holevoCost Φ m ≤ holevoChi Φ` for every point `m : HolevoManifold n N`. -/
theorem neg_holevoCost_le_holevoChi {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) (m : HolevoManifold n N) :
    -holevoCost Φ m ≤ holevoChi Φ := by
  rw [holevoCost, neg_neg]
  exact holevoChiEnsemble_le_holevoChi Φ (fun i ↦ m.1.nonneg i) m.1.sum_eq_one
    (fun i ↦ (m.2 i).isDensityMatrix_toDensityMatrix)

private lemma holevoChiEnsemble_equiv {ι₁ ι₂ n k : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype n] [Fintype k] [DecidableEq k] (Φ : QuantumChannel n k)
    (e : ι₁ ≃ ι₂) (p : ι₂ → ℝ) (ρ : ι₂ → CStarMatrix n n ℂ) :
    holevoChiEnsemble Φ (p ∘ e) (ρ ∘ e) = holevoChiEnsemble Φ p ρ := by
  simp only [holevoChiEnsemble_def, Function.comp_def]
  rw [Equiv.sum_comp e (fun i ↦ p i • Φ (ρ i)),
    Equiv.sum_comp e (fun i ↦ p i * entropy2 (Φ (ρ i)))]

end HolevoCost

/-! ### 2. Spectral pure-state splitting -/

section SpectralSplitting

private def eigenPureState {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (j : n) : PureStateSphere n :=
  ⟨WithLp.toLp 2 (fun a : n ↦ (hB.eigenvectorUnitary : Matrix n n ℂ) a j), by
    have hunit : (star (hB.eigenvectorUnitary : Matrix n n ℂ) *
        (hB.eigenvectorUnitary : Matrix n n ℂ)) j j = 1 := by
      have hu := congrFun (congrFun (Unitary.coe_star_mul_self hB.eigenvectorUnitary) j) j
      rw [Matrix.one_apply_eq] at hu
      exact hu
    have hnormsq : ‖WithLp.toLp 2
        (fun a : n ↦ (hB.eigenvectorUnitary : Matrix n n ℂ) a j)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hre : RCLike.re ((star (hB.eigenvectorUnitary : Matrix n n ℂ) *
          (hB.eigenvectorUnitary : Matrix n n ℂ)) j j) = 1 := by
        rw [hunit]
        simp
      rw [Matrix.mul_apply, map_sum] at hre
      refine Eq.trans ?_ hre
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Matrix.star_apply, RCLike.star_def]
    nlinarith [norm_nonneg (WithLp.toLp 2
      (fun a : n ↦ (hB.eigenvectorUnitary : Matrix n n ℂ) a j))]⟩

private lemma toDensityMatrix_eq_pureState {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    ψ.toDensityMatrix = CStarMatrix.pureState (WithLp.ofLp ψ.1) :=
  PureStateSphere.toDensityMatrix_def ψ

private lemma spectral_pure_decomp {n : Type*} [Fintype n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    ∃ (w : n → ℝ) (ψ : n → PureStateSphere n),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        ρ = ∑ j, w j • (ψ j).toDensityMatrix := by
  classical
  let B : Matrix n n ℂ := CStarMatrix.ofMatrix.symm ρ
  have hB : B.IsHermitian := hρ.isHermitian
  refine ⟨hB.eigenvalues, eigenPureState hB,
    fun j ↦ hρ.posSemidef.eigenvalues_nonneg j, ?_, ?_⟩
  · have htr := hB.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one] at htr
    rw [hρ.trace] at htr
    have htr_re := congrArg RCLike.re htr
    simpa using htr_re.symm
  · ext a b
    have happ := hB.apply_eq_sum_eigenvalues a b
    simp_rw [toDensityMatrix_eq_pureState]
    simpa [B, eigenPureState, CStarMatrix.pureState_apply,
      CStarMatrix.sum_apply, CStarMatrix.smul_apply, Complex.real_smul, mul_assoc] using happ

/-- Any finite ensemble of input density matrices can be refined into a finite ensemble of pure
states whose Holevo information is at least as large. -/
theorem exists_pure_ensemble_ge {ι n k : Type*} [Fintype ι] [Fintype n] [Fintype k]
    [DecidableEq k] (Φ : QuantumChannel n k)
    {p : ι → ℝ} {ρ : ι → CStarMatrix n n ℂ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hρ : ∀ i, CStarMatrix.IsDensityMatrix (ρ i)) :
    ∃ (L : ℕ) (q : Fin L → ℝ) (ψ : Fin L → PureStateSphere n),
      (∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧
        holevoChiEnsemble Φ p ρ ≤ holevoChiEnsemble Φ q (fun j ↦ (ψ j).toDensityMatrix) := by
  classical
  choose w φ hw0 hw1 hdecomp using fun i : ι ↦ spectral_pure_decomp (hρ i)
  let qPair : ι × n → ℝ := fun ik ↦ p ik.1 * w ik.1 ik.2
  let ψPair : ι × n → PureStateSphere n := fun ik ↦ φ ik.1 ik.2
  have hq0 : ∀ ik, 0 ≤ qPair ik := fun ik ↦ mul_nonneg (hp ik.1) (hw0 ik.1 ik.2)
  have hq1 : ∑ ik, qPair ik = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [qPair, ← Finset.mul_sum, hw1, mul_one, hp₁]
  have havg :
      ∑ ik, qPair ik • Φ ((ψPair ik).toDensityMatrix) = ∑ i, p i • Φ (ρ i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ j : n, (p i * w i j) • Φ ((φ i j).toDensityMatrix)
        = p i • ∑ j : n, w i j • Φ ((φ i j).toDensityMatrix) := by
          simp_rw [mul_smul, ← Finset.smul_sum]
      _ = p i • Φ (∑ j : n, w i j • (φ i j).toDensityMatrix) := by
          rw [map_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact (map_real_smul Φ (w i j) (φ i j).toDensityMatrix).symm
      _ = p i • Φ (ρ i) := by rw [← hdecomp i]
  have hcond :
      ∑ ik, qPair ik * entropy2 (Φ ((ψPair ik).toDensityMatrix)) ≤
        ∑ i, p i * entropy2 (Φ (ρ i)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp_rw [qPair, ψPair, mul_assoc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hp i)
    have hconc := sum_mul_entropy2_le (n := k) Finset.univ
      (fun j _ ↦ hw0 i j) (hw1 i)
      (fun j _ ↦ Φ.map_isDensityMatrix ((φ i j).isDensityMatrix_toDensityMatrix))
    have hmap :
        ∑ j : n, w i j • Φ ((φ i j).toDensityMatrix) = Φ (ρ i) := by
      calc ∑ j : n, w i j • Φ ((φ i j).toDensityMatrix)
          = Φ (∑ j : n, w i j • (φ i j).toDensityMatrix) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact (map_real_smul Φ (w i j) (φ i j).toDensityMatrix).symm
        _ = Φ (ρ i) := by rw [← hdecomp i]
    rwa [hmap] at hconc
  let e : Fin (Fintype.card (ι × n)) ≃ ι × n := (Fintype.equivFin (ι × n)).symm
  refine ⟨Fintype.card (ι × n), qPair ∘ e, ψPair ∘ e,
    fun j ↦ hq0 (e j), (Equiv.sum_comp e qPair).trans hq1, ?_⟩
  have hcomp :
      holevoChiEnsemble Φ (qPair ∘ e) (fun j ↦ ((ψPair ∘ e) j).toDensityMatrix) =
        holevoChiEnsemble Φ (qPair ∘ e) ((fun ik ↦ (ψPair ik).toDensityMatrix) ∘ e) := rfl
  rw [hcomp, holevoChiEnsemble_equiv Φ e qPair (fun ik ↦ (ψPair ik).toDensityMatrix),
    holevoChiEnsemble_def, holevoChiEnsemble_def, havg]
  linarith

end SpectralSplitting

/-! ### 3. Carathéodory cardinality reduction to `≤ d_A^2` pure states -/

section CaratheodoryReduction

private def hermitianToRealTuple {n : Type*} [Fintype n] (e : n ≃ Fin (Fintype.card n)) :
    selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ((n × n) → ℝ) where
  toFun H ij :=
    if e ij.1 = e ij.2 then RCLike.re (H.1 ij.1 ij.1)
    else if e ij.1 < e ij.2 then RCLike.re (H.1 ij.1 ij.2)
    else RCLike.im (H.1 ij.2 ij.1)
  map_add' H₁ H₂ := by
    ext ⟨i, j⟩
    by_cases h1 : e i = e j <;> by_cases h2 : e i < e j <;> simp [h1, h2]
  map_smul' r H := by
    ext ⟨i, j⟩
    by_cases h1 : e i = e j <;> by_cases h2 : e i < e j <;> simp [h1, h2]

private lemma hermitianToRealTuple_injective {n : Type*} [Fintype n]
    (e : n ≃ Fin (Fintype.card n)) :
    Function.Injective (hermitianToRealTuple e) := by
  intro H₁ H₂ h
  suffices hmat : H₁.1 = H₂.1 from Subtype.ext hmat
  have hherm₁ : ∀ i j, H₁.1 j i = star (H₁.1 i j) := fun i j ↦ by
    have hstar : star H₁.1 = H₁.1 := H₁.2
    have hji := congrFun (congrFun hstar j) i
    simpa [Matrix.star_apply] using hji.symm
  have hherm₂ : ∀ i j, H₂.1 j i = star (H₂.1 i j) := fun i j ↦ by
    have hstar : star H₂.1 = H₂.1 := H₂.2
    have hji := congrFun (congrFun hstar j) i
    simpa [Matrix.star_apply] using hji.symm
  have hentry : ∀ i j, e i ≤ e j → H₁.1 i j = H₂.1 i j := by
    intro i j hij
    rcases lt_or_eq_of_le hij with hlt | heq
    · have hne : e i ≠ e j := ne_of_lt hlt
      have hre := congrFun h (i, j)
      simp only [hermitianToRealTuple, LinearMap.coe_mk, AddHom.coe_mk, hne, hlt,
        ↓reduceIte] at hre
      have hne' : e j ≠ e i := ne_of_gt hlt
      have hlt' : ¬ e j < e i := not_lt.mpr hij
      have him := congrFun h (j, i)
      simp only [hermitianToRealTuple, LinearMap.coe_mk, AddHom.coe_mk, hne', hlt',
        ↓reduceIte] at him
      exact Complex.ext hre him
    · have hij_eq : i = j := e.injective heq
      subst hij_eq
      have hre := congrFun h (i, i)
      simp only [hermitianToRealTuple, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte] at hre
      have him₁ : (H₁.1 i i).im = 0 := by
        have h1 := congrArg Complex.im (hherm₁ i i)
        simp only [RCLike.star_def, Complex.conj_im] at h1
        linarith
      have him₂ : (H₂.1 i i).im = 0 := by
        have h2 := congrArg Complex.im (hherm₂ i i)
        simp only [RCLike.star_def, Complex.conj_im] at h2
        linarith
      exact Complex.ext hre (him₁.trans him₂.symm)
  ext i j
  rcases le_total (e i) (e j) with hij | hji
  · exact hentry i j hij
  · calc H₁.1 i j = star (H₁.1 j i) := hherm₁ j i
      _ = star (H₂.1 j i) := congrArg star (hentry j i hji)
      _ = H₂.1 i j := (hherm₂ j i).symm

private lemma exists_nontrivial_relation_of_card_gt {n : Type*} [Fintype n] {k : ℕ}
    (hk : Fintype.card n ^ 2 < k) (A : Fin k → selfAdjoint (Matrix n n ℂ))
    (htr : ∀ j, (A j).1.trace = 1) :
    ∃ α : Fin k → ℝ, (∃ j, α j ≠ 0) ∧ ∑ j, α j • A j = 0 ∧ ∑ j, α j = 0 := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let L : selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ((n × n) → ℝ) := hermitianToRealTuple e
  have hfin : Module.finrank ℝ ((n × n) → ℝ) < Fintype.card (Fin k) := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, ← sq]
    exact hk
  have hnotind : ¬ LinearIndependent ℝ (L ∘ A) := fun hli ↦
    not_lt_of_ge hli.fintype_card_le_finrank hfin
  rw [Fintype.not_linearIndependent_iff] at hnotind
  obtain ⟨α, hsumL, j₀, hj₀⟩ := hnotind
  have hsum : ∑ j, α j • A j = 0 := by
    apply hermitianToRealTuple_injective e
    change L (∑ j, α j • A j) = L 0
    rw [map_sum, map_zero]
    simpa [L, Function.comp_def] using hsumL
  have htr_sum : ∑ j, α j = 0 := by
    have h0 : (∑ j, α j • A j).1.trace = 0 := by rw [hsum]; simp
    have hsum_val : (∑ j, α j • A j).1 = ∑ j, α j • (A j).1 := by
      ext a b
      simp
    rw [hsum_val, Matrix.trace_sum] at h0
    simp only [Matrix.trace_smul, htr, Complex.real_smul, mul_one, ← Complex.ofReal_sum] at h0
    exact Complex.ofReal_injective h0
  exact ⟨α, ⟨j₀, hj₀⟩, hsum, htr_sum⟩

private def pureSelfAdjoint {n : Type*} [Fintype n] (ψ : PureStateSphere n) :
    selfAdjoint (Matrix n n ℂ) :=
  ⟨CStarMatrix.ofMatrix.symm ψ.toDensityMatrix,
    ψ.isDensityMatrix_toDensityMatrix.isHermitian.isSelfAdjoint⟩

private lemma caratheodory_reduce_weights {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) {L : ℕ} (ψ : Fin L → PureStateSphere n) :
    ∀ (m : ℕ) (q : Fin L → ℝ),
      (∀ j, 0 ≤ q j) → (∑ j, q j = 1) →
      (Finset.univ.filter (fun j ↦ q j ≠ 0)).card = m →
      ∃ q' : Fin L → ℝ,
        (∀ j, 0 ≤ q' j) ∧ (∑ j, q' j = 1) ∧
        (Finset.univ.filter (fun j ↦ q' j ≠ 0)).card ≤ Fintype.card n ^ 2 ∧
        (∑ j, q' j • (ψ j).toDensityMatrix = ∑ j, q j • (ψ j).toDensityMatrix) ∧
        (∑ j, q' j * entropy2 (Φ (ψ j).toDensityMatrix) ≤
          ∑ j, q j * entropy2 (Φ (ψ j).toDensityMatrix)) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro q hq0 hq1 hcard
    by_cases hm : m ≤ Fintype.card n ^ 2
    · exact ⟨q, hq0, hq1, hcard ▸ hm, rfl, le_rfl⟩
    · push Not at hm
      let s : Finset (Fin L) := Finset.univ.filter (fun j ↦ q j ≠ 0)
      have hscard : Fintype.card n ^ 2 < s.card := by simpa [s, hcard] using hm
      let es : Fin s.card ≃ s := s.equivFin.symm
      let A : Fin s.card → selfAdjoint (Matrix n n ℂ) := fun idx ↦ pureSelfAdjoint (ψ (es idx).1)
      have hAtr : ∀ idx, (A idx).1.trace = 1 := fun idx ↦
        (ψ (es idx).1).isDensityMatrix_toDensityMatrix.trace
      obtain ⟨α₀, ⟨idx₀, hidx₀⟩, hsumA₀, hsumα₀⟩ :=
        exists_nontrivial_relation_of_card_gt hscard A hAtr
      let c : Fin L → ℝ := fun j ↦ entropy2 (Φ (ψ j).toDensityMatrix)
      let α : Fin s.card → ℝ :=
        if 0 ≤ ∑ idx, α₀ idx * c (es idx).1 then α₀ else fun idx ↦ -α₀ idx
      have hα_ne : α idx₀ ≠ 0 := by
        dsimp only [α]
        split_ifs <;> simp [hidx₀]
      have hsumA : ∑ idx, α idx • A idx = 0 := by
        dsimp only [α]
        split_ifs
        · exact hsumA₀
        · simp [neg_smul, Finset.sum_neg_distrib, hsumA₀]
      have hsumα : ∑ idx, α idx = 0 := by
        dsimp only [α]
        split_ifs
        · exact hsumα₀
        · simp [Finset.sum_neg_distrib, hsumα₀]
      have hsumc : 0 ≤ ∑ idx, α idx * c (es idx).1 := by
        dsimp only [α]
        split_ifs with hpos
        · exact hpos
        · simp only [neg_mul, Finset.sum_neg_distrib, Left.nonneg_neg_iff]
          exact le_of_lt (not_le.mp hpos)
      have hex_pos : ∃ idx : Fin s.card, 0 < α idx := by
        by_contra hno
        push Not at hno
        have hzero : α idx₀ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonpos fun idx _ ↦ hno idx).mp hsumα idx₀
            (Finset.mem_univ idx₀)
        exact hα_ne hzero
      let posSet : Finset (Fin s.card) := Finset.univ.filter (fun idx ↦ 0 < α idx)
      have hpos_ne : posSet.Nonempty := by
        obtain ⟨idx, hidx⟩ := hex_pos
        exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx⟩⟩
      obtain ⟨idx₁, hidx₁_mem, hidx₁_min⟩ :=
        posSet.exists_min_image (fun idx ↦ q (es idx).1 / α idx) hpos_ne
      have hα₁ : 0 < α idx₁ := (Finset.mem_filter.mp hidx₁_mem).2
      let t : ℝ := q (es idx₁).1 / α idx₁
      have ht0 : 0 ≤ t := div_nonneg (hq0 _) hα₁.le
      let αExt : Fin L → ℝ := fun j ↦ if hj : j ∈ s then α (es.symm ⟨j, hj⟩) else 0
      have hαExt_apply (idx : Fin s.card) : αExt (es idx).1 = α idx := by
        simp [αExt, (es idx).2]
      have hsum_αExt : ∑ j, αExt j = 0 := by
        have h1 : ∑ j, αExt j = ∑ j ∈ s, αExt j := by
          rw [← Finset.sum_subset (Finset.subset_univ s)]
          intro j _ hjs
          simp [αExt, hjs]
        rw [h1, ← Finset.sum_coe_sort s αExt, ← Equiv.sum_comp es]
        simp_rw [hαExt_apply]
        exact hsumα
      have hsum_αExt_dens : ∑ j, αExt j • (ψ j).toDensityMatrix = 0 := by
        have h1 : ∑ j, αExt j • (ψ j).toDensityMatrix =
            ∑ j ∈ s, αExt j • (ψ j).toDensityMatrix := by
          rw [← Finset.sum_subset (Finset.subset_univ s)]
          intro j _ hjs
          simp [αExt, hjs]
        rw [h1, ← Finset.sum_coe_sort s (fun j ↦ αExt j • (ψ j).toDensityMatrix),
          ← Equiv.sum_comp es]
        simp_rw [hαExt_apply]
        have hmat : (∑ idx, α idx • A idx).1 = 0 := by rw [hsumA]; rfl
        ext a b
        have hab := congrFun (congrFun hmat a) b
        simpa [A, pureSelfAdjoint, Matrix.sum_apply, Matrix.smul_apply, CStarMatrix.sum_apply,
          CStarMatrix.smul_apply] using hab
      have hsum_αExt_c : 0 ≤ ∑ j, αExt j * c j := by
        have h1 : ∑ j, αExt j * c j = ∑ j ∈ s, αExt j * c j := by
          rw [← Finset.sum_subset (Finset.subset_univ s)]
          intro j _ hjs
          simp [αExt, hjs]
        rw [h1, ← Finset.sum_coe_sort s (fun j ↦ αExt j * c j), ← Equiv.sum_comp es]
        simp_rw [hαExt_apply]
        exact hsumc
      let q₁ : Fin L → ℝ := fun j ↦ q j - t * αExt j
      have hq₁_0 : ∀ j, 0 ≤ q₁ j := by
        intro j
        by_cases hjs : j ∈ s
        · let idx := es.symm ⟨j, hjs⟩
          have hj_eq : (es idx).1 = j := congrArg Subtype.val (es.apply_symm_apply ⟨j, hjs⟩)
          have hαj : αExt j = α idx := by
            rw [← hj_eq, hαExt_apply]
          by_cases hαpos : 0 < α idx
          · have hmem : idx ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hαpos⟩
            have hle := hidx₁_min idx hmem
            rw [hj_eq] at hle
            have hmul : t * α idx ≤ q j := (le_div_iff₀ hαpos).mp hle
            dsimp only [q₁]
            rw [hαj]
            linarith
          · push Not at hαpos
            dsimp only [q₁]
            rw [hαj]
            nlinarith [hq0 j]
        · dsimp only [q₁]
          simp [αExt, hjs, hq0 j]
      have hq₁_1 : ∑ j, q₁ j = 1 := by
        simp only [q₁, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_αExt, mul_zero, sub_zero,
          hq1]
      have hq₁_dens : ∑ j, q₁ j • (ψ j).toDensityMatrix = ∑ j, q j • (ψ j).toDensityMatrix := by
        simp only [q₁, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
          hsum_αExt_dens, smul_zero, sub_zero]
      have hq₁_c : ∑ j, q₁ j * c j ≤ ∑ j, q j * c j := by
        simp only [q₁, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
        nlinarith
      have hq₁_zero_idx₁ : q₁ (es idx₁).1 = 0 := by
        dsimp only [q₁, t]
        rw [hαExt_apply, div_mul_cancel₀ _ (ne_of_gt hα₁), sub_self]
      let s₁ : Finset (Fin L) := Finset.univ.filter (fun j ↦ q₁ j ≠ 0)
      have hs₁_sub : s₁ ⊆ s.erase (es idx₁).1 := by
        intro j hj
        have hq₁_ne : q₁ j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hj_ne : j ≠ (es idx₁).1 := fun heq ↦ hq₁_ne (heq ▸ hq₁_zero_idx₁)
        refine Finset.mem_erase.mpr ⟨hj_ne, ?_⟩
        by_contra hjs
        have hq0j : q j = 0 := by simpa [s] using hjs
        apply hq₁_ne
        simp [q₁, αExt, hjs, hq0j]
      have hs₁_lt : s₁.card < m := by
        rw [← hcard]
        exact lt_of_le_of_lt (Finset.card_le_card hs₁_sub) (Finset.card_erase_lt_of_mem (es idx₁).2)
      obtain ⟨q', hq'0, hq'1, hq'card, hq'dens, hq'c⟩ :=
        ih s₁.card hs₁_lt q₁ hq₁_0 hq₁_1 rfl
      exact ⟨q', hq'0, hq'1, hq'card, hq'dens.trans hq₁_dens, hq'c.trans hq₁_c⟩

/-- **Schumacher–Westmoreland pure-state cardinality reduction**: any finite pure-state ensemble
on a nonempty $d_A$-dimensional input space can be reduced to at most $d_A^2$ pure states without
decreasing its Holevo information. -/
theorem exists_pure_ensemble_card_le_sq {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : QuantumChannel n k) {L : ℕ} (q : Fin L → ℝ) (ψ : Fin L → PureStateSphere n)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) :
    ∃ (r : ℕ) (w : Fin r → ℝ) (φ : Fin r → PureStateSphere n),
      r ≤ Fintype.card n ^ 2 ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        holevoChiEnsemble Φ q (fun j ↦ (ψ j).toDensityMatrix) ≤
          holevoChiEnsemble Φ w (fun i ↦ (φ i).toDensityMatrix) := by
  classical
  obtain ⟨q', hq'0, hq'1, hq'card, hq'dens, hq'c⟩ :=
    caratheodory_reduce_weights Φ ψ (Finset.univ.filter (fun j ↦ q j ≠ 0)).card q hq0 hq1 rfl
  let s : Finset (Fin L) := Finset.univ.filter (fun j ↦ q' j ≠ 0)
  let es : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun i ↦ q' (es i).1, fun i ↦ ψ (es i).1, hq'card,
    fun i ↦ hq'0 (es i).1, ?_, ?_⟩
  · rw [Equiv.sum_comp es (fun x : s ↦ q' x.1), Finset.sum_coe_sort s q',
      Finset.sum_subset (Finset.subset_univ s) (fun j _ hjs ↦ by simpa [s] using hjs)]
    exact hq'1
  · have hsum_dens :
        ∑ i : Fin s.card, q' (es i).1 • Φ ((ψ (es i).1).toDensityMatrix) =
          ∑ j : Fin L, q' j • Φ ((ψ j).toDensityMatrix) := by
      rw [Equiv.sum_comp es (fun x : s ↦ q' x.1 • Φ ((ψ x.1).toDensityMatrix)),
        Finset.sum_coe_sort s (fun j ↦ q' j • Φ ((ψ j).toDensityMatrix)),
        Finset.sum_subset (Finset.subset_univ s) (fun j _ hjs ↦ by
          have h0 : q' j = 0 := by simpa [s] using hjs
          simp [h0])]
    have hsum_ent :
        ∑ i : Fin s.card, q' (es i).1 * entropy2 (Φ ((ψ (es i).1).toDensityMatrix)) =
          ∑ j : Fin L, q' j * entropy2 (Φ ((ψ j).toDensityMatrix)) := by
      rw [Equiv.sum_comp es (fun x : s ↦ q' x.1 * entropy2 (Φ ((ψ x.1).toDensityMatrix))),
        Finset.sum_coe_sort s (fun j ↦ q' j * entropy2 (Φ ((ψ j).toDensityMatrix))),
        Finset.sum_subset (Finset.subset_univ s) (fun j _ hjs ↦ by
          have h0 : q' j = 0 := by simpa [s] using hjs
          simp [h0])]
    have havg :
        ∑ j : Fin L, q' j • Φ ((ψ j).toDensityMatrix) =
          ∑ j : Fin L, q j • Φ ((ψ j).toDensityMatrix) := by
      have h1 : ∑ j : Fin L, q' j • Φ ((ψ j).toDensityMatrix) =
          Φ (∑ j : Fin L, q' j • (ψ j).toDensityMatrix) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ (map_real_smul Φ (q' j) (ψ j).toDensityMatrix).symm
      have h2 : ∑ j : Fin L, q j • Φ ((ψ j).toDensityMatrix) =
          Φ (∑ j : Fin L, q j • (ψ j).toDensityMatrix) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ (map_real_smul Φ (q j) (ψ j).toDensityMatrix).symm
      rw [h1, h2, hq'dens]
    rw [holevoChiEnsemble_def, holevoChiEnsemble_def, hsum_dens, hsum_ent, havg]
    linarith

end CaratheodoryReduction

/-! ### 4. Positive-weight padding onto `HolevoSearchSpace n` -/

section PositivePadding

private def padIdx {N : ℕ} (r : ℕ) (hr0 : 0 < r) (i : Fin N) : Fin r :=
  if h : i.1 < r then ⟨i.1, h⟩ else ⟨0, hr0⟩

private def padWeights {N : ℕ} (r : ℕ) (hr0 : 0 < r) (w : Fin r → ℝ) (i : Fin N) : ℝ :=
  if h : i.1 = 0 ∨ r ≤ i.1 then w ⟨0, hr0⟩ / ((N - r + 1 : ℕ) : ℝ)
  else w ⟨i.1, by omega⟩

private lemma padWeights_pos {N r : ℕ} (hr0 : 0 < r) {w : Fin r → ℝ}
    (hwpos : ∀ j, 0 < w j) (i : Fin N) : 0 < padWeights r hr0 w i := by
  dsimp only [padWeights]
  split_ifs
  · exact div_pos (hwpos _) (Nat.cast_pos.mpr (by omega))
  · exact hwpos _

private lemma sum_padWeights_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N r : ℕ} (hr0 : 0 < r) (hrN : r ≤ N) (w : Fin r → ℝ) (g : Fin r → E) :
    ∑ i : Fin N, padWeights r hr0 w i • g (padIdx r hr0 i) = ∑ j : Fin r, w j • g j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := padIdx r hr0)
    (t := Finset.univ) (fun i _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = ⟨0, hr0⟩ := Fin.ext hj0
    subst hj_eq
    let fib : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i.1 = 0 ∨ r ≤ i.1)
    have hfib_eq : Finset.univ.filter (fun i : Fin N ↦ padIdx r hr0 i = ⟨0, hr0⟩) = fib := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib]
      dsimp only [padIdx]
      split_ifs with h
      · simp only [Fin.ext_iff]
        omega
      · simp only [true_iff]
        omega
    have hfib_card : fib.card = N - r + 1 := by
      have hcompl : (Finset.univ \ fib) =
          Finset.univ.filter (fun i : Fin N ↦ 0 < i.1 ∧ i.1 < r) := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, fib]
        omega
      have hmap : (Finset.univ \ fib).card = r - 1 := by
        rw [hcompl, ← Finset.card_range (r - 1)]
        refine Finset.card_bij (fun (i : Fin N) _ ↦ i.1 - 1) ?_ ?_ ?_
        · intro i hi
          have h := (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          exact Fin.ext (by omega)
        · intro b hb
          have hb' : b < r - 1 := Finset.mem_range.mp hb
          have hb1 : b + 1 < r := Nat.add_lt_of_lt_sub hb'
          refine ⟨⟨b + 1, lt_of_lt_of_le hb1 hrN⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Nat.zero_lt_succ b, hb1⟩⟩, ?_⟩
          simp
      have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ fib)
      rw [hmap, Finset.card_univ, Fintype.card_fin] at hsub
      omega
    rw [hfib_eq]
    have hterm : ∀ i ∈ fib,
        padWeights r hr0 w i • g (padIdx r hr0 i) =
          (w ⟨0, hr0⟩ / ((N - r + 1 : ℕ) : ℝ)) • g ⟨0, hr0⟩ := by
      intro i hi
      have hcond : i.1 = 0 ∨ r ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hidx : padIdx r hr0 i = ⟨0, hr0⟩ := by
        dsimp only [padIdx]
        split_ifs with h
        · have hi0 : i.1 = 0 := by omega
          ext
          exact hi0
        · rfl
      simp [padWeights, hcond, hidx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfib_card, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  · have hfib_eq : Finset.univ.filter (fun i : Fin N ↦ padIdx r hr0 i = j) =
        {⟨j.1, lt_of_lt_of_le j.2 hrN⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases h : i.1 < r <;> simp [padIdx, h, Fin.ext_iff]
      omega
    rw [hfib_eq, Finset.sum_singleton]
    have hidx : padIdx r hr0 ⟨j.1, lt_of_lt_of_le j.2 hrN⟩ = j := by
      dsimp only [padIdx]
      split_ifs with h
      · rfl
      · omega
    have hw_eq : padWeights r hr0 w ⟨j.1, lt_of_lt_of_le j.2 hrN⟩ = w j := by
      dsimp only [padWeights]
      split_ifs with h
      · omega
      · congr 1
    rw [hidx, hw_eq]

/-- For any finite ensemble of input density matrices on a nonempty input space, there exists a
point `m : HolevoSearchSpace n` on $\mathcal{M}_{d_A^2 + 1}$ whose negated Holevo cost
`-holevoCost Φ m` is at least the Holevo information of the ensemble. -/
theorem exists_holevoSearchSpace_ge {ι n k : Type*} [Fintype ι] [Fintype n]
    [Fintype k] [DecidableEq k] (Φ : QuantumChannel n k)
    {p : ι → ℝ} {ρ : ι → CStarMatrix n n ℂ}
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hρ : ∀ i, CStarMatrix.IsDensityMatrix (ρ i)) :
    ∃ m : HolevoSearchSpace n, holevoChiEnsemble Φ p ρ ≤ -holevoCost Φ m := by
  classical
  obtain ⟨L, q, ψ, hq0, hq1, hpure⟩ := exists_pure_ensemble_ge Φ hp hp₁ hρ
  obtain ⟨r, w, φ, hrN, hw0, hw1, hcar⟩ := exists_pure_ensemble_card_le_sq Φ q ψ hq0 hq1
  let s : Finset (Fin r) := Finset.univ.filter (fun j ↦ w j ≠ 0)
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hw_all0 : ∀ j, w j = 0 := fun j ↦ by
      by_contra hne
      have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [hemp] at hj
      exact Finset.notMem_empty j hj
    simp [hw_all0] at hw1
  have hr0 : 0 < s.card := Finset.card_pos.mpr hs_ne
  let es : Fin s.card ≃ s := s.equivFin.symm
  let wPos : Fin s.card → ℝ := fun j ↦ w (es j).1
  let φPos : Fin s.card → PureStateSphere n := fun j ↦ φ (es j).1
  have hwPos_pos : ∀ j, 0 < wPos j := fun j ↦
    lt_of_le_of_ne (hw0 _) (Ne.symm (Finset.mem_filter.mp (es j).2).2)
  have hwPos_sum : ∑ j, wPos j = 1 := by
    rw [Equiv.sum_comp es (fun x : s ↦ w x.1), Finset.sum_coe_sort s w,
      Finset.sum_subset (Finset.subset_univ s) (fun j _ hjs ↦ by simpa [s] using hjs)]
    exact hw1
  have hpos_chi :
      holevoChiEnsemble Φ w (fun j ↦ (φ j).toDensityMatrix) =
        holevoChiEnsemble Φ wPos (fun j ↦ (φPos j).toDensityMatrix) := by
    have hdens :
        ∑ j, wPos j • Φ ((φPos j).toDensityMatrix) =
          ∑ j, w j • Φ ((φ j).toDensityMatrix) := by
      rw [Equiv.sum_comp es (fun x : s ↦ w x.1 • Φ ((φ x.1).toDensityMatrix)),
        Finset.sum_coe_sort s (fun j ↦ w j • Φ ((φ j).toDensityMatrix)),
        Finset.sum_subset (Finset.subset_univ s) (fun j _ hjs ↦ by
          have h0 : w j = 0 := by simpa [s] using hjs
          simp [h0])]
    have hent :
        ∑ j, wPos j * entropy2 (Φ ((φPos j).toDensityMatrix)) =
          ∑ j, w j * entropy2 (Φ ((φ j).toDensityMatrix)) := by
      rw [Equiv.sum_comp es (fun x : s ↦ w x.1 * entropy2 (Φ ((φ x.1).toDensityMatrix))),
        Finset.sum_coe_sort s (fun j ↦ w j * entropy2 (Φ ((φ j).toDensityMatrix))),
        Finset.sum_subset (Finset.subset_univ s) (fun j _ hjs ↦ by
          have h0 : w j = 0 := by simpa [s] using hjs
          simp [h0])]
    rw [holevoChiEnsemble_def, holevoChiEnsemble_def, hdens, hent]
  have hsN : s.card ≤ Fintype.card n ^ 2 :=
    (Finset.card_le_univ s).trans (by simpa using hrN)
  let pOpen : OpenSimplex (Fintype.card n ^ 2) :=
    ⟨padWeights s.card hr0 wPos,
      padWeights_pos hr0 hwPos_pos,
      by
        have h1 := sum_padWeights_smul (E := ℝ) hr0 hsN wPos (fun _ ↦ (1 : ℝ))
        simpa [smul_eq_mul, mul_one, hwPos_sum] using h1⟩
  let m : HolevoSearchSpace n :=
    ⟨pOpen, fun i ↦ φPos (padIdx s.card hr0 i)⟩
  refine ⟨m, ?_⟩
  have hpad_dens :
      ∑ i, m.1.1 i • Φ ((m.2 i).toDensityMatrix) =
        ∑ j, wPos j • Φ ((φPos j).toDensityMatrix) :=
    sum_padWeights_smul hr0 hsN wPos (fun j ↦ Φ ((φPos j).toDensityMatrix))
  have hpad_ent :
      ∑ i, m.1.1 i * entropy2 (Φ ((m.2 i).toDensityMatrix)) =
        ∑ j, wPos j * entropy2 (Φ ((φPos j).toDensityMatrix)) := by
    simpa [smul_eq_mul] using
      sum_padWeights_smul (E := ℝ) hr0 hsN wPos (fun j ↦ entropy2 (Φ ((φPos j).toDensityMatrix)))
  have hm_eq : -holevoCost Φ m = holevoChiEnsemble Φ wPos (fun j ↦ (φPos j).toDensityMatrix) := by
    rw [holevoCost, neg_neg, holevoChiEnsemble_def, holevoChiEnsemble_def, hpad_dens, hpad_ent]
  linarith

end PositivePadding

/-! ### 5. Compactness and attainment of Holevo capacity on `HolevoSearchSpace n` -/

section Attainment

private lemma continuous_sum_finset {α M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {ι : Type*} (s : Finset ι)
    {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact h1.add h2

private abbrev ClosedSimplex (N : ℕ) : Type :=
  { p : Fin N → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 }

private instance instCompactSpaceClosedSimplex (N : ℕ) : CompactSpace (ClosedSimplex N) := by
  have hclosed : IsClosed { p : Fin N → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 } := by
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (continuous_sum_finset Finset.univ fun i _ ↦ continuous_apply i)
        continuous_const)
  have hsub : { p : Fin N → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 } ⊆
      Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1) := by
    rintro p ⟨hp0, hp1⟩ i _
    refine ⟨hp0 i, ?_⟩
    calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ i)
      _ = 1 := hp1
  exact isCompact_iff_compactSpace.mp
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub)

private instance instTopologicalSpacePureStateSphere (n : Type*) [Fintype n] :
    TopologicalSpace (PureStateSphere n) :=
  inferInstanceAs (TopologicalSpace { ψ : EuclideanSpace ℂ n // ‖ψ‖ = 1 })

private instance instCompactSpacePureStateSphere (n : Type*) [Fintype n] :
    CompactSpace (PureStateSphere n) := by
  have heq : { ψ : EuclideanSpace ℂ n | ‖ψ‖ = 1 } =
      Metric.sphere (0 : EuclideanSpace ℂ n) 1 := by
    ext ψ
    simp
  have hcomp : IsCompact { ψ : EuclideanSpace ℂ n | ‖ψ‖ = 1 } := by
    rw [heq]
    exact isCompact_sphere (0 : EuclideanSpace ℂ n) 1
  exact isCompact_iff_compactSpace.mp hcomp

private abbrev ClosedSimplexTuple (n : Type*) [Fintype n] (N : ℕ) : Type _ :=
  ClosedSimplex N × (Fin N → PureStateSphere n)

private def closedSimplexCost {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (x : ClosedSimplexTuple n N) : ℝ :=
  -holevoChiEnsemble Φ x.1.1 (fun i ↦ (x.2 i).toDensityMatrix)

private lemma continuous_toDensityMatrix (n : Type*) [Fintype n] :
    Continuous (fun ψ : PureStateSphere n ↦ ψ.toDensityMatrix) := by
  classical
  have hdecomp : ∀ ψ : PureStateSphere n,
      ψ.toDensityMatrix =
        ∑ i : n, ∑ j : n,
          (WithLp.ofLp ψ.1 i * star (WithLp.ofLp ψ.1 j)) • CStarMatrix.stdBasis i j := by
    intro ψ
    ext a b
    rw [toDensityMatrix_eq_pureState]
    simp only [CStarMatrix.pureState_apply,
      CStarMatrix.sum_apply, CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b]
    · simp
    · intro j hj; simp [hj]
    · intro i hi; simp [hi]
  have heq : (fun ψ : PureStateSphere n ↦ ψ.toDensityMatrix) =
      fun ψ ↦ ∑ i : n, ∑ j : n,
        ((WithLp.ofLp ψ.1 : n → ℂ) i * star ((WithLp.ofLp ψ.1 : n → ℂ) j)) •
          CStarMatrix.stdBasis i j :=
    funext hdecomp
  rw [heq]
  refine continuous_sum_finset Finset.univ fun i _ ↦
    continuous_sum_finset Finset.univ fun j _ ↦ ?_
  have h1 : Continuous (fun ψ : PureStateSphere n ↦ (WithLp.ofLp ψ.1 : n → ℂ) i) :=
    (PiLp.continuous_apply 2 (fun _ : n ↦ ℂ) i).comp continuous_subtype_val
  have h2 : Continuous (fun ψ : PureStateSphere n ↦ (WithLp.ofLp ψ.1 : n → ℂ) j) :=
    (PiLp.continuous_apply 2 (fun _ : n ↦ ℂ) j).comp continuous_subtype_val
  exact (h1.mul (continuous_star.comp h2)).smul continuous_const

private lemma isDensityMatrix_mem_cfcDomain {k : Type*} [Fintype k] [DecidableEq k]
    {σ : CStarMatrix k k ℂ} (hσ : CStarMatrix.IsDensityMatrix σ) :
    CStarMatrix.ofMatrix.symm σ ∈
      { A : Matrix k k ℂ | IsSelfAdjoint A ∧ spectrum ℝ A ⊆ Set.Icc 0 1 } := by
  refine ⟨hσ.isHermitian.isSelfAdjoint, ?_⟩
  intro x hx
  rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  refine ⟨hσ.posSemidef.eigenvalues_nonneg j, ?_⟩
  have hsum : ∑ i, hσ.isHermitian.eigenvalues i = 1 := by
    have htr := hσ.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one] at htr
    rw [hσ.trace] at htr
    have htr_re := congrArg RCLike.re htr
    simpa using htr_re.symm
  calc hσ.isHermitian.eigenvalues j ≤ ∑ i, hσ.isHermitian.eigenvalues i :=
        Finset.single_le_sum (fun i _ ↦ hσ.posSemidef.eigenvalues_nonneg i) (Finset.mem_univ j)
    _ = 1 := hsum

open scoped Matrix.Norms.L2Operator in
private lemma continuous_entropy2_comp {X k : Type*} [TopologicalSpace X]
    [Fintype k] [DecidableEq k] (g : X → CStarMatrix k k ℂ)
    (hg_cont : Continuous g) (hg_dens : ∀ x, CStarMatrix.IsDensityMatrix (g x)) :
    Continuous (fun x ↦ entropy2 (g x)) := by
  have hcfc : ContinuousOn (cfc Real.negMulLog)
      { A : Matrix k k ℂ | IsSelfAdjoint A ∧ spectrum ℝ A ⊆ Set.Icc 0 1 } :=
    continuousOn_cfc (Matrix k k ℂ) isCompact_Icc Real.negMulLog
      Real.continuous_negMulLog.continuousOn
  have hsymm_cont : Continuous (fun σ : CStarMatrix k k ℂ ↦ CStarMatrix.ofMatrix.symm σ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j
  have hmap : Continuous (fun x ↦ cfc Real.negMulLog (CStarMatrix.ofMatrix.symm (g x))) :=
    hcfc.comp_continuous (hsymm_cont.comp hg_cont)
      (fun x ↦ isDensityMatrix_mem_cfcDomain (hg_dens x))
  have htr : Continuous (fun A : Matrix k k ℂ ↦ RCLike.re A.trace) :=
    RCLike.continuous_re.comp
      (continuous_sum_finset Finset.univ fun i _ ↦ continuous_apply_apply i i)
  have heq : (fun x ↦ entropy2 (g x)) =
      fun x ↦ RCLike.re (cfc Real.negMulLog (CStarMatrix.ofMatrix.symm (g x))).trace /
        Real.log 2 := by
    funext x
    rw [entropy2_def, Matrix.vonNeumannEntropy_def]
  rw [heq]
  exact (htr.comp hmap).div_const (Real.log 2)

private lemma continuous_quantumChannel {n k : Type*} [Fintype n] [Fintype k]
    (Φ : QuantumChannel n k) : Continuous (fun σ : CStarMatrix n n ℂ ↦ Φ σ) := by
  classical
  have hdecomp : ∀ σ : CStarMatrix n n ℂ,
      Φ σ = ∑ a : n, ∑ b : n, σ a b • Φ (CStarMatrix.stdBasis a b) := by
    intro σ
    have hσ : σ = ∑ a : n, ∑ b : n, σ a b • CStarMatrix.stdBasis a b := by
      ext i j
      simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply,
        smul_eq_mul]
      rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j]
      · simp
      · intro b hb; simp [hb]
      · intro a ha; simp [ha]
    conv_lhs => rw [hσ]
    simp_rw [map_sum, map_smul]
  have heq : (fun σ : CStarMatrix n n ℂ ↦ Φ σ) =
      fun σ ↦ ∑ a : n, ∑ b : n, σ a b • Φ (CStarMatrix.stdBasis a b) := funext hdecomp
  rw [heq]
  refine continuous_sum_finset Finset.univ fun a _ ↦
    continuous_sum_finset Finset.univ fun b _ ↦ ?_
  have hentry : Continuous (fun σ : CStarMatrix n n ℂ ↦ σ a b) :=
    continuous_apply_apply a b
  exact hentry.smul continuous_const

private lemma continuous_closedSimplexCost {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {N : ℕ} (Φ : QuantumChannel n k) :
    Continuous (closedSimplexCost Φ : ClosedSimplexTuple n N → ℝ) := by
  have hΦ_cont : Continuous (fun σ : CStarMatrix n n ℂ ↦ Φ σ) := continuous_quantumChannel Φ
  have hp_cont (i : Fin N) : Continuous (fun x : ClosedSimplexTuple n N ↦ x.1.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hψ_cont (i : Fin N) :
      Continuous (fun x : ClosedSimplexTuple n N ↦ (x.2 i).toDensityMatrix) :=
    (continuous_toDensityMatrix n).comp ((continuous_apply i).comp continuous_snd)
  have hΦψ_cont (i : Fin N) :
      Continuous (fun x : ClosedSimplexTuple n N ↦ Φ ((x.2 i).toDensityMatrix)) :=
    hΦ_cont.comp (hψ_cont i)
  have havg_cont :
      Continuous (fun x : ClosedSimplexTuple n N ↦
        ∑ i, x.1.1 i • Φ ((x.2 i).toDensityMatrix)) :=
    continuous_sum_finset Finset.univ fun i _ ↦ (hp_cont i).smul (hΦψ_cont i)
  have havg_dens (x : ClosedSimplexTuple n N) :
      CStarMatrix.IsDensityMatrix (∑ i, x.1.1 i • Φ ((x.2 i).toDensityMatrix)) := by
    rw [CStarMatrix.isDensityMatrix_iff]
    refine ⟨Finset.sum_nonneg fun i _ ↦ CStarMatrix.nonneg_iff_posSemidef.mpr
      ((Φ.map_isDensityMatrix ((x.2 i).isDensityMatrix_toDensityMatrix)).posSemidef.smul
        (x.1.2.1 i)), ?_⟩
    rw [CStarMatrix.trace_sum]
    simp only [CStarMatrix.trace_smul,
      fun i ↦ (Φ.map_isDensityMatrix ((x.2 i).isDensityMatrix_toDensityMatrix)).trace_eq_one,
      Complex.real_smul, mul_one, ← Complex.ofReal_sum, x.1.2.2, Complex.ofReal_one]
  have hent_avg :
      Continuous (fun x : ClosedSimplexTuple n N ↦
        entropy2 (∑ i, x.1.1 i • Φ ((x.2 i).toDensityMatrix))) :=
    continuous_entropy2_comp _ havg_cont havg_dens
  have hent_sum :
      Continuous (fun x : ClosedSimplexTuple n N ↦
        ∑ i, x.1.1 i * entropy2 (Φ ((x.2 i).toDensityMatrix))) :=
    continuous_sum_finset Finset.univ fun i _ ↦
      (hp_cont i).mul (continuous_entropy2_comp _ (hΦψ_cont i)
        (fun x ↦ Φ.map_isDensityMatrix ((x.2 i).isDensityMatrix_toDensityMatrix)))
  have heq : (closedSimplexCost Φ : ClosedSimplexTuple n N → ℝ) =
      fun x ↦ (∑ i, x.1.1 i * entropy2 (Φ ((x.2 i).toDensityMatrix))) -
        entropy2 (∑ i, x.1.1 i • Φ ((x.2 i).toDensityMatrix)) := by
    funext x
    simp [closedSimplexCost, holevoChiEnsemble_def]
  rw [heq]
  exact hent_sum.sub hent_avg

private lemma exists_min_closedSimplexTuple {n k : Type*} [Fintype n] [Nonempty n]
    [Fintype k] [DecidableEq k] (N : ℕ) [NeZero N] (Φ : QuantumChannel n k) :
    ∃ xStar : ClosedSimplexTuple n N,
      ∀ x : ClosedSimplexTuple n N, closedSimplexCost Φ xStar ≤ closedSimplexCost Φ x := by
  have hne : Nonempty (ClosedSimplexTuple n N) := by
    let p₀ := OpenSimplex.uniform N
    exact ⟨⟨⟨p₀.1, fun i ↦ p₀.nonneg i, p₀.sum_eq_one⟩, fun _ ↦ Classical.arbitrary _⟩⟩
  obtain ⟨xStar, _, hxMin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_closedSimplexCost (N := N) Φ).continuousOn
  exact ⟨xStar, fun x ↦ hxMin (Set.mem_univ x)⟩

/-- **Exact attainment on `HolevoSearchSpace n`**: for any quantum channel `Φ` on a nonempty
finite-dimensional input space, the Holevo cost function attains its global minimum on the product
manifold $\mathcal{M}_{d_A^2 + 1}$, and the negative minimum equals `holevoChi Φ`. -/
theorem exists_isMinOn_holevoCost {n k : Type*} [Fintype n] [Nonempty n]
    [Fintype k] [DecidableEq k] (Φ : QuantumChannel n k) :
    ∃ m : HolevoSearchSpace n,
      (∀ m' : HolevoSearchSpace n, holevoCost Φ m ≤ holevoCost Φ m') ∧
        holevoChi Φ = -holevoCost Φ m := by
  have hN_ne : NeZero (Fintype.card n ^ 2) :=
    ⟨Nat.ne_of_gt (sq_pos_of_pos Fintype.card_pos)⟩
  obtain ⟨xStar, hxMin⟩ := exists_min_closedSimplexTuple (Fintype.card n ^ 2) Φ
  have hp0 : ∀ i, 0 ≤ xStar.1.1 i := xStar.1.2.1
  have hp1 : ∑ i, xStar.1.1 i = 1 := xStar.1.2.2
  have hψ : ∀ i, CStarMatrix.IsDensityMatrix (xStar.2 i).toDensityMatrix :=
    fun i ↦ (xStar.2 i).isDensityMatrix_toDensityMatrix
  have hx_le_chi : -closedSimplexCost Φ xStar ≤ holevoChi Φ := by
    dsimp only [closedSimplexCost]
    rw [neg_neg]
    exact holevoChiEnsemble_le_holevoChi Φ hp0 hp1 hψ
  have hchi_le_x : holevoChi Φ ≤ -closedSimplexCost Φ xStar := by
    rw [holevoChi_def]
    refine csSup_le ?_ ?_
    · obtain ⟨m₀⟩ := (inferInstance : Nonempty (HolevoSearchSpace n))
      exact ⟨_, Fintype.card n ^ 2, m₀.1.1, fun i ↦ (m₀.2 i).toDensityMatrix,
        fun i ↦ m₀.1.nonneg i, m₀.1.sum_eq_one,
        fun i ↦ (m₀.2 i).isDensityMatrix_toDensityMatrix, rfl⟩
    · rintro _ ⟨M, p, ρ, hp, hp₁, hρ, rfl⟩
      obtain ⟨m, hm⟩ := exists_holevoSearchSpace_ge Φ hp hp₁ hρ
      let xm : ClosedSimplexTuple n (Fintype.card n ^ 2) :=
        ⟨⟨m.1.1, fun i ↦ m.1.nonneg i, m.1.sum_eq_one⟩, m.2⟩
      have hxm_le : closedSimplexCost Φ xStar ≤ holevoCost Φ m :=
        hxMin xm
      linarith
  obtain ⟨mStar, hmStar⟩ := exists_holevoSearchSpace_ge Φ hp0 hp1 hψ
  have hmStar_eq : -holevoCost Φ mStar = -closedSimplexCost Φ xStar := by
    have h1 : -holevoCost Φ mStar ≤ holevoChi Φ := neg_holevoCost_le_holevoChi Φ mStar
    dsimp only [closedSimplexCost] at hmStar hchi_le_x ⊢
    linarith
  refine ⟨mStar, fun m' ↦ ?_, ?_⟩
  · have h1 := neg_holevoCost_le_holevoChi Φ m'
    linarith
  · linarith

/-- **Manifold optimization formulation (`Eq:holevo_cap_pure`)**: the Holevo capacity of a quantum
channel `Φ` on a nonempty finite-dimensional input system equals the negative infimum of the
Holevo cost function over $\mathcal{M}_{d_A^2 + 1}$. -/
theorem holevoChi_eq_neg_sInf_holevoCost {n k : Type*} [Fintype n] [Nonempty n]
    [Fintype k] [DecidableEq k] (Φ : QuantumChannel n k) :
    holevoChi Φ = -sInf ((fun m : HolevoSearchSpace n ↦ holevoCost Φ m) '' Set.univ) := by
  obtain ⟨mStar, hmMin, hchi⟩ := exists_isMinOn_holevoCost Φ
  have hinf : sInf ((fun m : HolevoSearchSpace n ↦ holevoCost Φ m) '' Set.univ) =
      holevoCost Φ mStar := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨-holevoChi Φ, by
        rintro _ ⟨m', _, rfl⟩
        linarith [neg_holevoCost_le_holevoChi Φ m']⟩ ⟨mStar, Set.mem_univ mStar, rfl⟩
    · refine le_csInf ⟨holevoCost Φ mStar, mStar, Set.mem_univ mStar, rfl⟩ ?_
      rintro _ ⟨m', _, rfl⟩
      exact hmMin m'
  rw [hinf, hchi]

end Attainment

end

end Papers.arxiv_2501_11576
