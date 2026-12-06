module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.PSDTensorDuality

/-!
# Self-Duality Dichotomy, Swap Witnesses, and Entanglement Witnesses

Exact characterization of when the real and complex positive-semidefinite tensor cones
$\mathrm{PSDT}_{\mathbb{F}}(\mathbf{d})$ are self-dual versus strictly contained in their dual
cones, explicit non-PSD swap-type block-positive witnesses whenever at least two modes have
dimension $\ge 2$, metric-projection entanglement witnesses separating every entangled density
matrix from $\mathrm{Sep}(\mathbf{d})$, and an explicit Bell-state witness for *Convex semidefinite
tensor optimization and quantum entanglement* (`arXiv:2511.05258v2`).

## Main declarations

- **Self-duality dichotomy and strict inclusion**: `Papers.arxiv_2511_05258.singleModeIdxEquiv`,
  `Papers.arxiv_2511_05258.isSelfDual_realPsdtCone_of_not_two_ge_two`,
  `Papers.arxiv_2511_05258.isSelfDual_hermPsdtCone_of_not_two_ge_two`,
  `Papers.arxiv_2511_05258.isSelfDual_realPsdtCone_unipartite`,
  `Papers.arxiv_2511_05258.isSelfDual_hermPsdtCone_unipartite`,
  `Papers.arxiv_2511_05258.isSelfDual_realPsdtCone_two_one`,
  `Papers.arxiv_2511_05258.isSelfDual_hermPsdtCone_two_one`,
  `Papers.arxiv_2511_05258.realPsdtCone_lt_innerDual_iff`,
  `Papers.arxiv_2511_05258.hermPsdtCone_lt_innerDual_iff`.
- **Swap block-positive witnesses**: `Papers.arxiv_2511_05258.swapIdx`,
  `Papers.arxiv_2511_05258.IsSwapEntry`, `Papers.arxiv_2511_05258.realSwapWitness`,
  `Papers.arxiv_2511_05258.hermSwapWitness`,
  `Papers.arxiv_2511_05258.realSwapWitness_mem_innerDual`,
  `Papers.arxiv_2511_05258.realSwapWitness_not_mem_realPsdtCone`,
  `Papers.arxiv_2511_05258.hermSwapWitness_mem_innerDual`,
  `Papers.arxiv_2511_05258.hermSwapWitness_not_mem_hermPsdtCone`.
- **Entanglement witnesses and metric-projection separation**:
  `Papers.arxiv_2511_05258.IsEntanglementWitnessFor`,
  `Papers.arxiv_2511_05258.not_mem_separableStates_of_witness`,
  `Papers.arxiv_2511_05258.exists_closestSeparableState`,
  `Papers.arxiv_2511_05258.metricProjWitness`,
  `Papers.arxiv_2511_05258.metricProjWitness_mem_innerDual`,
  `Papers.arxiv_2511_05258.inner_metricProjWitness_self_neg`,
  `Papers.arxiv_2511_05258.exists_entanglementWitness_of_not_mem_separableStates`,
  `Papers.arxiv_2511_05258.bellWitness`,
  `Papers.arxiv_2511_05258.bellWitness_isEntanglementWitness`,
  `Papers.arxiv_2511_05258.bellState_not_mem_separableStates`.

## Source correspondence

Corresponds to `paperv2.tex` (`arXiv:2511.05258v2`, Section 2.1):
- Self-duality dichotomy (`m = 1` vs `m ≥ 2` strict dual inclusion, `paperv2.tex` L475,
  L504–507): `Papers.arxiv_2511_05258.isSelfDual_realPsdtCone_unipartite`,
  `Papers.arxiv_2511_05258.isSelfDual_hermPsdtCone_unipartite`,
  `Papers.arxiv_2511_05258.realPsdtCone_lt_innerDual_iff`,
  `Papers.arxiv_2511_05258.hermPsdtCone_lt_innerDual_iff`.
- Metric-projection entanglement witnesses (`paperv2.tex` L511–518):
  `Papers.arxiv_2511_05258.IsEntanglementWitnessFor`,
  `Papers.arxiv_2511_05258.metricProjWitness`,
  `Papers.arxiv_2511_05258.exists_entanglementWitness_of_not_mem_separableStates`,
  `Papers.arxiv_2511_05258.bellWitness_isEntanglementWitness`.

## Formalization Notes

In `paperv2.tex` (`arXiv:2511.05258v2`, Section 2.1, L475), the proposition asserts that
$\mathrm{PSDT}_{\mathbb{F}}^*(\mathbf{d})$ strictly contains
$\mathrm{PSDT}_{\mathbb{F}}(\mathbf{d})$
for all $m \ge 2$. When some subsystem has dimension $d_k = 0$ or at most one subsystem has
dimension $\ge 2$ (for instance $\mathbf{d} = (2, 1)$), every product tensor collapses to a matrix
in a single mode and $\mathrm{PSDT}_{\mathbb{F}}(\mathbf{d})$ remains self-dual; see
`Papers.arxiv_2511_05258.isSelfDual_realPsdtCone_two_one` and
`Papers.arxiv_2511_05258.isSelfDual_hermPsdtCone_two_one`. Adding the sharp condition
`(∀ k, 0 < d k) ∧ ∃ k₁ k₂, k₁ ≠ k₂ ∧ 2 ≤ d k₁ ∧ 2 ≤ d k₂` gives the exact characterization in
`Papers.arxiv_2511_05258.realPsdtCone_lt_innerDual_iff` and
`Papers.arxiv_2511_05258.hermPsdtCone_lt_innerDual_iff`.
-/

public section

open scoped ComplexOrder Kronecker

namespace Papers.arxiv_2511_05258

/-! ### Self-duality when at most one subsystem has dimension `≥ 2` -/

/-- Index equivalence identifying `TensorIdx d` with `Fin (d k₀)` when every other mode `k ≠ k₀`
has local dimension `1`. -/
def singleModeIdxEquiv {m : ℕ} {d : Fin m → ℕ} {k₀ : Fin m} (h1 : ∀ k ≠ k₀, d k = 1) :
    TensorIdx d ≃ Fin (d k₀) where
  toFun σ := σ k₀
  invFun i k :=
    if hk : k = k₀ then Fin.cast (congrArg d hk.symm) i else ⟨0, h1 k hk ▸ Nat.one_pos⟩
  left_inv σ := funext fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp
    · simp only [hk, ↓reduceDIte]
      have hdk : d k = 1 := h1 k hk
      apply Fin.ext
      have hlt := (σ k).2
      omega
  right_inv _ := by simp

@[simp] lemma singleModeIdxEquiv_apply {m : ℕ} {d : Fin m → ℕ} {k₀ : Fin m}
    (h1 : ∀ k ≠ k₀, d k = 1) (σ : TensorIdx d) : singleModeIdxEquiv h1 σ = σ k₀ := by rfl

@[simp] lemma singleModeIdxEquiv_symm_apply_self {m : ℕ} {d : Fin m → ℕ} {k₀ : Fin m}
    (h1 : ∀ k ≠ k₀, d k = 1) (i : Fin (d k₀)) :
    (singleModeIdxEquiv h1).symm i k₀ = i := by
  simp [singleModeIdxEquiv]

lemma singleModeIdxEquiv_symm_apply_ne {m : ℕ} {d : Fin m → ℕ} {k₀ : Fin m}
    (h1 : ∀ k ≠ k₀, d k = 1) (i : Fin (d k₀)) {k : Fin m} (hk : k ≠ k₀) :
    ((singleModeIdxEquiv h1).symm i k).1 = 0 := by
  simp [singleModeIdxEquiv, hk]

private lemma mode_cases_of_not_two_ge_two {m : ℕ} (d : Fin m → ℕ)
    (h : ¬ ∃ k₁ k₂ : Fin m, k₁ ≠ k₂ ∧ 2 ≤ d k₁ ∧ 2 ≤ d k₂) :
    (∃ k₀, d k₀ = 0) ∨ (m = 0 ∧ ∀ k, 0 < d k) ∨
      (0 < m ∧ (∀ k, 0 < d k) ∧ ∃ k₀ : Fin m, ∀ k ≠ k₀, d k = 1) := by
  by_cases hd0 : ∀ k, 0 < d k
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact .inr (.inl ⟨rfl, hd0⟩)
    · right; right
      refine ⟨hm, hd0, ?_⟩
      by_cases hex : ∃ k₀ : Fin m, 2 ≤ d k₀
      · rcases hex with ⟨k₀, hk₀⟩
        refine ⟨k₀, fun k hk ↦ ?_⟩
        have hlt : d k < 2 := by
          by_contra! hge
          exact h ⟨k₀, k, hk.symm, hk₀, hge⟩
        have hpos := hd0 k
        omega
      · push Not at hex
        exact ⟨⟨0, hm⟩, fun k _ ↦ by have hpos := hd0 k; have hlt := hex k; omega⟩
  · push Not at hd0
    rcases hd0 with ⟨k₀, hk₀⟩
    exact .inl ⟨k₀, by omega⟩

private def emptyTensorSingleIdx {m : ℕ} (hm : m = 0) (d : Fin m → ℕ) : TensorIdx d :=
  fun k ↦ Fin.elim0 (hm ▸ k)

private lemma tensorIdx_subsingleton_of_m_eq_zero {m : ℕ} (hm : m = 0) (d : Fin m → ℕ) :
    Subsingleton (TensorIdx d) :=
  ⟨fun _ _ ↦ funext fun k ↦ Fin.elim0 (hm ▸ k)⟩

private def liftSingleModeVec {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {d : Fin m → ℕ}
    (k₀ : Fin m) (h1 : ∀ k ≠ k₀, d k = 1) (u : EuclideanSpace 𝕜 (Fin (d k₀))) :
    ∀ k, EuclideanSpace 𝕜 (Fin (d k)) :=
  fun k ↦
    if hk : k = k₀ then WithLp.toLp 2 fun i ↦ u.ofLp (Fin.cast (congrArg d hk) i)
    else EuclideanSpace.single ⟨0, h1 k hk ▸ Nat.one_pos⟩ 1

private lemma prod_liftSingleModeVec_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {d : Fin m → ℕ}
    {k₀ : Fin m} (h1 : ∀ k ≠ k₀, d k = 1) (u : EuclideanSpace 𝕜 (Fin (d k₀)))
    (i j : Fin (d k₀)) :
    (∏ k : Fin m, (liftSingleModeVec k₀ h1 u k).ofLp ((singleModeIdxEquiv h1).symm i k) *
        star ((liftSingleModeVec k₀ h1 u k).ofLp ((singleModeIdxEquiv h1).symm j k))) =
      u.ofLp i * star (u.ofLp j) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hrest :
      (∏ k ∈ Finset.univ.erase k₀,
          (liftSingleModeVec k₀ h1 u k).ofLp ((singleModeIdxEquiv h1).symm i k) *
            star ((liftSingleModeVec k₀ h1 u k).ofLp ((singleModeIdxEquiv h1).symm j k))) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
      have hdk : d k = 1 := h1 k hne
      have hi0 : (singleModeIdxEquiv h1).symm i k = ⟨0, hdk ▸ Nat.one_pos⟩ :=
        Fin.ext (singleModeIdxEquiv_symm_apply_ne h1 i hne)
      have hj0 : (singleModeIdxEquiv h1).symm j k = ⟨0, hdk ▸ Nat.one_pos⟩ :=
        Fin.ext (singleModeIdxEquiv_symm_apply_ne h1 j hne)
      simp [liftSingleModeVec, hne, hi0, hj0]
  rw [hrest, mul_one]
  simp [liftSingleModeVec, singleModeIdxEquiv_symm_apply_self]

/-- Whenever at most one subsystem has dimension `≥ 2` (or some subsystem has dimension `0`),
`realPsdtCone d` is self-dual. -/
theorem isSelfDual_realPsdtCone_of_not_two_ge_two {m : ℕ} (d : Fin m → ℕ)
    (h : ¬ ∃ k₁ k₂ : Fin m, k₁ ≠ k₂ ∧ 2 ≤ d k₁ ∧ 2 ≤ d k₂) :
    (realPsdtCone d).IsSelfDual := by
  classical
  rw [ProperCone.isSelfDual_iff]
  refine le_antisymm (fun w hw ↦ ?_) (realPsdtCone_le_innerDual d)
  rcases mode_cases_of_not_two_ge_two d h with ⟨k₀, hk₀⟩ | ⟨rfl, _⟩ | ⟨_, _, k₀, hk₀⟩
  · have : IsEmpty (Fin (d k₀)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    have : IsEmpty (TensorIdx d) := ⟨fun σ ↦ IsEmpty.false (σ k₀)⟩
    have hw0 : w = 0 := Subsingleton.elim w 0
    exact hw0 ▸ (realPsdtCone d).zero_mem
  · let σ₀ : TensorIdx d := emptyTensorSingleIdx rfl d
    have hsub : Subsingleton (TensorIdx d) := tensorIdx_subsingleton_of_m_eq_zero rfl d
    let x₀ : ∀ k : Fin 0, EuclideanSpace ℝ (Fin (d k)) := fun k ↦ Fin.elim0 k
    have hx₀ : 0 ≤ inner ℝ (realProdTensor x₀) w := (mem_innerDual_realPsdtCone_iff.mp hw) x₀
    have hval : inner ℝ (realProdTensor x₀) w = w.toMatrix σ₀ σ₀ := by
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, toMatrix_realProdTensor_apply]
      rw [Finset.sum_eq_single σ₀, Finset.sum_eq_single σ₀]
      · simp
      · intro τ _ hτ; exact False.elim (hτ (hsub.elim τ σ₀))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro σ _ hσ; exact False.elim (hσ (hsub.elim σ σ₀))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hval] at hx₀
    have hw_eq : w = w.toMatrix σ₀ σ₀ • realProdTensor x₀ := by
      ext σ τ
      have hσ : σ = σ₀ := hsub.elim σ σ₀
      have hτ : τ = σ₀ := hsub.elim τ σ₀
      subst hσ; subst hτ
      simp [toMatrix_realProdTensor_apply]
    rw [hw_eq]
    exact (realPsdtCone d).smul_mem (realProdTensor_mem_realPsdtCone x₀) hx₀
  · let e : TensorIdx d ≃ Fin (d k₀) := singleModeIdxEquiv hk₀
    let W : Matrix.SymmFrobenius (Fin (d k₀)) :=
      Matrix.SymmFrobenius.ofIsSymm (w.toMatrix.submatrix e.symm e.symm)
        (Matrix.isHermitian_iff_isSymm.mp (w.isHermitian_toMatrix.submatrix e.symm))
    have hW_psd : W.toMatrix.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg W.isHermitian_toMatrix fun u ↦ ?_
      let uLp : EuclideanSpace ℝ (Fin (d k₀)) := WithLp.toLp 2 u
      let x := liftSingleModeVec k₀ hk₀ uLp
      have h0 : 0 ≤ inner ℝ (realProdTensor x) w := (mem_innerDual_realPsdtCone_iff.mp hw) x
      have heval : inner ℝ (realProdTensor x) w = star u ⬝ᵥ W.toMatrix.mulVec u := by
        rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec, star_trivial,
          Finset.mul_sum]
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hprod := prod_liftSingleModeVec_eq hk₀ uLp i j
        simp only [star_trivial] at hprod
        dsimp only [x]
        rw [toMatrix_realProdTensor_apply, hprod]
        dsimp only [W]
        simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.submatrix_apply, uLp]
        have hw_sym := congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp
          w.isHermitian_toMatrix).eq (e.symm j)) (e.symm i)
        simp only [Matrix.transpose_apply] at hw_sym
        rw [hw_sym]
        ring
      rwa [heval] at h0
    obtain ⟨r, u, hu⟩ := exists_sum_outerSelf_of_posSemidef_symm hW_psd
    have hw_eq : w = ∑ i : Fin r, realProdTensor (liftSingleModeVec k₀ hk₀ (u i)) := by
      ext α β
      have hab := congrArg (fun M : Matrix.SymmFrobenius (Fin (d k₀)) ↦
        M.toMatrix (e α) (e β)) hu
      dsimp only [W] at hab
      simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.submatrix_apply,
        e.symm_apply_apply, map_sum, Matrix.sum_apply,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply] at hab
      rw [hab, map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toMatrix_realProdTensor_apply]
      have hprod := prod_liftSingleModeVec_eq hk₀ (u i) (e α) (e β)
      dsimp only [e] at hprod
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hprod
      simp only [star_trivial] at hprod
      exact hprod.symm
    rw [hw_eq]
    exact Submodule.sum_mem (realPsdtCone d).toPointedCone fun i _ ↦
      realProdTensor_mem_realPsdtCone _

/-- Whenever at most one subsystem has dimension `≥ 2` (or some subsystem has dimension `0`),
`hermPsdtCone d` is self-dual. -/
theorem isSelfDual_hermPsdtCone_of_not_two_ge_two {m : ℕ} (d : Fin m → ℕ)
    (h : ¬ ∃ k₁ k₂ : Fin m, k₁ ≠ k₂ ∧ 2 ≤ d k₁ ∧ 2 ≤ d k₂) :
    (hermPsdtCone d).IsSelfDual := by
  classical
  rw [ProperCone.isSelfDual_iff]
  refine le_antisymm (fun w hw ↦ ?_) (hermPsdtCone_le_innerDual d)
  rcases mode_cases_of_not_two_ge_two d h with ⟨k₀, hk₀⟩ | ⟨rfl, _⟩ | ⟨_, _, k₀, hk₀⟩
  · have : IsEmpty (Fin (d k₀)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    have : IsEmpty (TensorIdx d) := ⟨fun σ ↦ IsEmpty.false (σ k₀)⟩
    have hw0 : w = 0 := Subsingleton.elim w 0
    exact hw0 ▸ (hermPsdtCone d).zero_mem
  · let σ₀ : TensorIdx d := emptyTensorSingleIdx rfl d
    have hsub : Subsingleton (TensorIdx d) := tensorIdx_subsingleton_of_m_eq_zero rfl d
    let x₀ : ∀ k : Fin 0, EuclideanSpace ℂ (Fin (d k)) := fun k ↦ Fin.elim0 k
    have hx₀ : 0 ≤ inner ℝ (hermProdTensor x₀) w := (mem_innerDual_hermPsdtCone_iff.mp hw) x₀
    have hval : inner ℝ (hermProdTensor x₀) w = (w.toMatrix σ₀ σ₀).re := by
      rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, Matrix.trace]
      congr 1
      simp only [Matrix.diag_apply, Matrix.mul_apply, toMatrix_hermProdTensor_apply]
      rw [Finset.sum_eq_single σ₀, Finset.sum_eq_single σ₀]
      · simp
      · intro τ _ hτ; exact False.elim (hτ (hsub.elim τ σ₀))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro σ _ hσ; exact False.elim (hσ (hsub.elim σ σ₀))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hval] at hx₀
    have him : (w.toMatrix σ₀ σ₀).im = 0 := by
      have hdiag : star (w.toMatrix σ₀ σ₀) = w.toMatrix σ₀ σ₀ := by
        simpa only [Matrix.conjTranspose_apply] using
          congrFun (congrFun w.isHermitian_toMatrix σ₀) σ₀
      have h' := congrArg Complex.im hdiag
      simp only [RCLike.star_def, Complex.conj_im] at h'
      linarith
    have hw_eq : w = (w.toMatrix σ₀ σ₀).re • hermProdTensor x₀ := by
      ext σ τ
      have hσ : σ = σ₀ := hsub.elim σ σ₀
      have hτ : τ = σ₀ := hsub.elim τ σ₀
      subst hσ; subst hτ
      simp only [toMatrix_hermProdTensor_apply, Finset.univ_eq_empty, Finset.prod_empty, map_smul,
        Matrix.smul_apply, Complex.real_smul, mul_one]
      exact Complex.ext rfl him
    rw [hw_eq]
    exact (hermPsdtCone d).smul_mem (hermProdTensor_mem_hermPsdtCone x₀) hx₀
  · let e : TensorIdx d ≃ Fin (d k₀) := singleModeIdxEquiv hk₀
    let W : Matrix.HermFrobenius (Fin (d k₀)) :=
      Matrix.HermFrobenius.ofIsHermitian (w.toMatrix.submatrix e.symm e.symm)
        (w.isHermitian_toMatrix.submatrix e.symm)
    have hW_psd : W.toMatrix.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg W.isHermitian_toMatrix fun u ↦ ?_
      rw [← Complex.re_nonneg_iff_nonneg (W.isHermitian_toMatrix.star_dotProduct_mulVec_comm u u)]
      let uLp : EuclideanSpace ℂ (Fin (d k₀)) := WithLp.toLp 2 u
      let x := liftSingleModeVec k₀ hk₀ uLp
      have h0 : 0 ≤ inner ℝ (hermProdTensor x) w := (mem_innerDual_hermPsdtCone_iff.mp hw) x
      have heval : inner ℝ (hermProdTensor x) w = (star u ⬝ᵥ W.toMatrix.mulVec u).re := by
        rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]
        congr 1
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [← Equiv.sum_comp e.symm]
        simp_rw [← Equiv.sum_comp e.symm (g := _)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hprod := prod_liftSingleModeVec_eq hk₀ uLp i j
        dsimp only [x]
        rw [toMatrix_hermProdTensor_apply, hprod]
        dsimp only [W]
        simp only [Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.submatrix_apply, uLp,
          Pi.star_apply]
        ring
      rwa [heval] at h0
    obtain ⟨r, u, hu⟩ := exists_sum_outerSelf_of_posSemidef_herm hW_psd
    have hw_eq : w = ∑ i : Fin r, hermProdTensor (liftSingleModeVec k₀ hk₀ (u i)) := by
      ext α β
      have hab := congrArg (fun M : Matrix.HermFrobenius (Fin (d k₀)) ↦
        M.toMatrix (e α) (e β)) hu
      dsimp only [W] at hab
      simp only [Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.submatrix_apply,
        e.symm_apply_apply, map_sum, Matrix.sum_apply, Matrix.HermFrobenius.toMatrix_outerSelf,
        Matrix.vecMulVec_apply] at hab
      rw [hab, map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toMatrix_hermProdTensor_apply]
      have hprod := prod_liftSingleModeVec_eq hk₀ (u i) (e α) (e β)
      dsimp only [e] at hprod
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hprod
      exact hprod.symm
    rw [hw_eq]
    exact Submodule.sum_mem (hermPsdtCone d).toPointedCone fun i _ ↦
      hermProdTensor_mem_hermPsdtCone _

/-- For `m = 1` (unipartite systems), `realPsdtCone d` is always self-dual. -/
theorem isSelfDual_realPsdtCone_unipartite (d : Fin 1 → ℕ) : (realPsdtCone d).IsSelfDual :=
  isSelfDual_realPsdtCone_of_not_two_ge_two d fun ⟨k₁, k₂, hk, _, _⟩ ↦
    hk ((Fin.eq_zero k₁).trans (Fin.eq_zero k₂).symm)

/-- For `m = 1` (unipartite systems), `hermPsdtCone d` is always self-dual. -/
theorem isSelfDual_hermPsdtCone_unipartite (d : Fin 1 → ℕ) : (hermPsdtCone d).IsSelfDual :=
  isSelfDual_hermPsdtCone_of_not_two_ge_two d fun ⟨k₁, k₂, hk, _, _⟩ ↦
    hk ((Fin.eq_zero k₁).trans (Fin.eq_zero k₂).symm)

/-- Explicit counterexample at `m = 2`, `d = ![2, 1]`: `realPsdtCone d` remains self-dual even
though `m ≥ 2` (`paperv2.tex` Section 2.1, L475). -/
theorem isSelfDual_realPsdtCone_two_one : (realPsdtCone (![2, 1] : Fin 2 → ℕ)).IsSelfDual :=
  isSelfDual_realPsdtCone_of_not_two_ge_two _ fun ⟨k₁, k₂, hk, h1, h2⟩ ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp at hk h1 h2

/-- Explicit counterexample at `m = 2`, `d = ![2, 1]`: `hermPsdtCone d` remains self-dual even
though `m ≥ 2` (`paperv2.tex` Section 2.1, L475). -/
theorem isSelfDual_hermPsdtCone_two_one : (hermPsdtCone (![2, 1] : Fin 2 → ℕ)).IsSelfDual :=
  isSelfDual_hermPsdtCone_of_not_two_ge_two _ fun ⟨k₁, k₂, hk, h1, h2⟩ ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp at hk h1 h2

/-! ### Swap witnesses and strict dual-cone inclusion -/

/-- Embedded `2 × 2` basis index `|a b⟩` supported on modes `k₁, k₂` and `0` elsewhere. -/
def swapIdx {m : ℕ} {d : Fin m → ℕ} (k₁ k₂ : Fin m) (hd : ∀ k, 0 < d k)
    (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) (a b : Fin 2) : TensorIdx d :=
  fun k ↦
    if hk1 : k = k₁ then Fin.cast (congrArg d hk1.symm) ⟨a.1, lt_of_lt_of_le a.2 h1⟩
    else if hk2 : k = k₂ then Fin.cast (congrArg d hk2.symm) ⟨b.1, lt_of_lt_of_le b.2 h2⟩
    else ⟨0, hd k⟩

/-- Definitional formula for `Papers.arxiv_2511_05258.swapIdx`. -/
lemma swapIdx_def {m : ℕ} {d : Fin m → ℕ} (k₁ k₂ : Fin m) (hd : ∀ k, 0 < d k)
    (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) (a b : Fin 2) (k : Fin m) :
    swapIdx k₁ k₂ hd h1 h2 a b k =
      if hk1 : k = k₁ then Fin.cast (congrArg d hk1.symm) ⟨a.1, lt_of_lt_of_le a.2 h1⟩
      else if hk2 : k = k₂ then Fin.cast (congrArg d hk2.symm) ⟨b.1, lt_of_lt_of_le b.2 h2⟩
      else ⟨0, hd k⟩ :=
  by rfl

@[simp] lemma swapIdx_apply_left {m : ℕ} {d : Fin m → ℕ} (k₁ k₂ : Fin m) (hd : ∀ k, 0 < d k)
    (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) (a b : Fin 2) :
    (swapIdx k₁ k₂ hd h1 h2 a b k₁).1 = a.1 := by
  simp [swapIdx_def]

@[simp] lemma swapIdx_apply_right {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂)
    (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) (a b : Fin 2) :
    (swapIdx k₁ k₂ hd h1 h2 a b k₂).1 = b.1 := by
  simp [swapIdx_def, hk.symm]

lemma swapIdx_apply_of_ne {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m}
    (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) (a b : Fin 2)
    {k : Fin m} (hk1 : k ≠ k₁) (hk2 : k ≠ k₂) :
    swapIdx k₁ k₂ hd h1 h2 a b k = ⟨0, hd k⟩ := by
  simp [swapIdx_def, hk1, hk2]

lemma swapIdx_injective {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂)
    (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) :
    Function.Injective fun p : Fin 2 × Fin 2 ↦ swapIdx k₁ k₂ hd h1 h2 p.1 p.2 := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
  have ha : a₁ = a₂ := Fin.ext <| by
    have := congrArg (fun σ : TensorIdx d ↦ (σ k₁).1) heq
    simpa using this
  have hb : b₁ = b₂ := Fin.ext <| by
    have := congrArg (fun σ : TensorIdx d ↦ (σ k₂).1) heq
    simpa [swapIdx_apply_right hk] using this
  exact Prod.ext ha hb

/-- Support predicate of the embedded partial-transpose Bell / swap witness
$|00\rangle\langle 00| + |11\rangle\langle 11| + |01\rangle\langle 10| +
|10\rangle\langle 01|$ on modes `(k₁, k₂)`. -/
def IsSwapEntry {m : ℕ} {d : Fin m → ℕ} (k₁ k₂ : Fin m) (hd : ∀ k, 0 < d k)
    (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) (σ τ : TensorIdx d) : Prop :=
  (σ = swapIdx k₁ k₂ hd h1 h2 0 0 ∧ τ = swapIdx k₁ k₂ hd h1 h2 0 0) ∨
  (σ = swapIdx k₁ k₂ hd h1 h2 1 1 ∧ τ = swapIdx k₁ k₂ hd h1 h2 1 1) ∨
  (σ = swapIdx k₁ k₂ hd h1 h2 0 1 ∧ τ = swapIdx k₁ k₂ hd h1 h2 1 0) ∨
  (σ = swapIdx k₁ k₂ hd h1 h2 1 0 ∧ τ = swapIdx k₁ k₂ hd h1 h2 0 1)

/-- Definitional formula for `Papers.arxiv_2511_05258.IsSwapEntry`. -/
lemma isSwapEntry_def {m : ℕ} {d : Fin m → ℕ} (k₁ k₂ : Fin m) (hd : ∀ k, 0 < d k)
    (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) (σ τ : TensorIdx d) :
    IsSwapEntry k₁ k₂ hd h1 h2 σ τ =
      ((σ = swapIdx k₁ k₂ hd h1 h2 0 0 ∧ τ = swapIdx k₁ k₂ hd h1 h2 0 0) ∨
      (σ = swapIdx k₁ k₂ hd h1 h2 1 1 ∧ τ = swapIdx k₁ k₂ hd h1 h2 1 1) ∨
      (σ = swapIdx k₁ k₂ hd h1 h2 0 1 ∧ τ = swapIdx k₁ k₂ hd h1 h2 1 0) ∨
      (σ = swapIdx k₁ k₂ hd h1 h2 1 0 ∧ τ = swapIdx k₁ k₂ hd h1 h2 0 1)) :=
  by rfl

/-- `Papers.arxiv_2511_05258.IsSwapEntry` is symmetric in `σ` and `τ`. -/
theorem isSwapEntry_symm {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m} (hd : ∀ k, 0 < d k)
    (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) {σ τ : TensorIdx d} :
    IsSwapEntry k₁ k₂ hd h1 h2 σ τ ↔ IsSwapEntry k₁ k₂ hd h1 h2 τ σ := by
  simp only [isSwapEntry_def]; tauto

/-- Real symmetric block-positive swap witness in `RealTensorSpace d` lying outside
`realPsdtCone d` when `k₁ ≠ k₂` and `d k₁, d k₂ ≥ 2`. -/
noncomputable def realSwapWitness {m : ℕ} {d : Fin m → ℕ} (k₁ k₂ : Fin m) (hd : ∀ k, 0 < d k)
    (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) : RealTensorSpace d := by
  classical
  exact Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun σ τ ↦ if IsSwapEntry k₁ k₂ hd h1 h2 σ τ then (1 : ℝ) else 0) <| by
      ext σ τ
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      exact ite_congr (propext (isSwapEntry_symm hd h1 h2).symm) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Entry formula for `realSwapWitness` on active swap entries. -/
lemma toMatrix_realSwapWitness_of_mem {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m}
    (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) {σ τ : TensorIdx d}
    (h : IsSwapEntry k₁ k₂ hd h1 h2 σ τ) :
    (realSwapWitness k₁ k₂ hd h1 h2).toMatrix σ τ = 1 := by
  classical
  change (Matrix.of fun α β ↦ if IsSwapEntry k₁ k₂ hd h1 h2 α β then (1 : ℝ) else 0) σ τ = 1
  simp [h]

/-- Entry formula for `realSwapWitness` off active swap entries. -/
lemma toMatrix_realSwapWitness_of_not_mem {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m}
    (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) {σ τ : TensorIdx d}
    (h : ¬ IsSwapEntry k₁ k₂ hd h1 h2 σ τ) :
    (realSwapWitness k₁ k₂ hd h1 h2).toMatrix σ τ = 0 := by
  classical
  change (Matrix.of fun α β ↦ if IsSwapEntry k₁ k₂ hd h1 h2 α β then (1 : ℝ) else 0) σ τ = 0
  simp [h]

/-- Complex Hermitian block-positive swap witness in `HermTensorSpace d` lying outside
`hermPsdtCone d` when `k₁ ≠ k₂` and `d k₁, d k₂ ≥ 2`. -/
noncomputable def hermSwapWitness {m : ℕ} {d : Fin m → ℕ} (k₁ k₂ : Fin m) (hd : ∀ k, 0 < d k)
    (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) : HermTensorSpace d := by
  classical
  exact Matrix.HermFrobenius.ofIsHermitian
    (Matrix.of fun σ τ ↦ if IsSwapEntry k₁ k₂ hd h1 h2 σ τ then (1 : ℂ) else 0) <| by
      ext σ τ
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [apply_ite star, star_one, star_zero]
      exact ite_congr (propext (isSwapEntry_symm hd h1 h2).symm) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Entry formula for `hermSwapWitness` on active swap entries. -/
lemma toMatrix_hermSwapWitness_of_mem {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m}
    (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) {σ τ : TensorIdx d}
    (h : IsSwapEntry k₁ k₂ hd h1 h2 σ τ) :
    (hermSwapWitness k₁ k₂ hd h1 h2).toMatrix σ τ = 1 := by
  classical
  change (Matrix.of fun α β ↦ if IsSwapEntry k₁ k₂ hd h1 h2 α β then (1 : ℂ) else 0) σ τ = 1
  simp [h]

/-- Entry formula for `hermSwapWitness` off active swap entries. -/
lemma toMatrix_hermSwapWitness_of_not_mem {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m}
    (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) {σ τ : TensorIdx d}
    (h : ¬ IsSwapEntry k₁ k₂ hd h1 h2 σ τ) :
    (hermSwapWitness k₁ k₂ hd h1 h2).toMatrix σ τ = 0 := by
  classical
  change (Matrix.of fun α β ↦ if IsSwapEntry k₁ k₂ hd h1 h2 α β then (1 : ℂ) else 0) σ τ = 0
  simp [h]

private lemma swap_trace_nonneg_of_entries {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {d : Fin m → ℕ}
    {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂) (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂)
    {W : Matrix (TensorIdx d) (TensorIdx d) 𝕜}
    (hW1 : ∀ σ τ, IsSwapEntry k₁ k₂ hd h1 h2 σ τ → W σ τ = 1)
    (hW0 : ∀ σ τ, ¬ IsSwapEntry k₁ k₂ hd h1 h2 σ τ → W σ τ = 0)
    (x : ∀ k, EuclideanSpace 𝕜 (Fin (d k))) :
    0 ≤ RCLike.re (∑ σ : TensorIdx d, ∑ τ : TensorIdx d,
      (∏ k : Fin m, (x k).ofLp (σ k) * star ((x k).ofLp (τ k))) * W τ σ) := by
  classical
  let s00 := swapIdx k₁ k₂ hd h1 h2 0 0
  let s11 := swapIdx k₁ k₂ hd h1 h2 1 1
  let s01 := swapIdx k₁ k₂ hd h1 h2 0 1
  let s10 := swapIdx k₁ k₂ hd h1 h2 1 0
  have hinj := swapIdx_injective hk hd h1 h2
  have hne_pair : ∀ p q : Fin 2 × Fin 2, p ≠ q →
      swapIdx k₁ k₂ hd h1 h2 p.1 p.2 ≠ swapIdx k₁ k₂ hd h1 h2 q.1 q.2 :=
    fun _ _ hpq h ↦ hpq (hinj h)
  have h00_11 : s00 ≠ s11 := hne_pair (0, 0) (1, 1) (by decide)
  have h00_01 : s00 ≠ s01 := hne_pair (0, 0) (0, 1) (by decide)
  have h00_10 : s00 ≠ s10 := hne_pair (0, 0) (1, 0) (by decide)
  have h11_01 : s11 ≠ s01 := hne_pair (1, 1) (0, 1) (by decide)
  have h11_10 : s11 ≠ s10 := hne_pair (1, 1) (1, 0) (by decide)
  have h01_10 : s01 ≠ s10 := hne_pair (0, 1) (1, 0) (by decide)
  let T : TensorIdx d → TensorIdx d → 𝕜 := fun σ τ ↦
    ∏ k : Fin m, (x k).ofLp (σ k) * star ((x k).ofLp (τ k))
  have hrow : ∀ σ : TensorIdx d,
      (∑ τ : TensorIdx d, T σ τ * W τ σ) =
        if σ = s00 then T s00 s00
        else if σ = s11 then T s11 s11
        else if σ = s01 then T s01 s10
        else if σ = s10 then T s10 s01
        else 0 := fun σ ↦ by
    by_cases hσ00 : σ = s00
    · subst hσ00
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single s00]
      · rw [hW1 s00 s00 (.inl ⟨rfl, rfl⟩), mul_one]
      · intro τ _ hτ
        have hnot : ¬ IsSwapEntry k₁ k₂ hd h1 h2 τ s00 := by
          simp only [isSwapEntry_def]
          rintro (⟨rfl, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩)
          · exact hτ rfl
          · exact h00_11 hs
          · exact h00_10 hs
          · exact h00_01 hs
        rw [hW0 τ s00 hnot, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · by_cases hσ11 : σ = s11
      · subst hσ11
        simp only [h00_11.symm, ↓reduceIte]
        rw [Finset.sum_eq_single s11]
        · rw [hW1 s11 s11 (.inr (.inl ⟨rfl, rfl⟩)), mul_one]
        · intro τ _ hτ
          have hnot : ¬ IsSwapEntry k₁ k₂ hd h1 h2 τ s11 := by
            simp only [isSwapEntry_def]
            rintro (⟨_, hs⟩ | ⟨rfl, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩)
            · exact h00_11 hs.symm
            · exact hτ rfl
            · exact h11_10 hs
            · exact h11_01 hs
          rw [hW0 τ s11 hnot, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · by_cases hσ01 : σ = s01
        · subst hσ01
          simp only [h00_01.symm, h11_01.symm, ↓reduceIte]
          rw [Finset.sum_eq_single s10]
          · rw [hW1 s10 s01 (.inr (.inr (.inr ⟨rfl, rfl⟩))), mul_one]
          · intro τ _ hτ
            have hnot : ¬ IsSwapEntry k₁ k₂ hd h1 h2 τ s01 := by
              simp only [isSwapEntry_def]
              rintro (⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨rfl, _⟩)
              · exact h00_01 hs.symm
              · exact h11_01 hs.symm
              · exact h01_10 hs
              · exact hτ rfl
            rw [hW0 τ s01 hnot, mul_zero]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · by_cases hσ10 : σ = s10
          · subst hσ10
            simp only [h00_10.symm, h11_10.symm, h01_10.symm, ↓reduceIte]
            rw [Finset.sum_eq_single s01]
            · rw [hW1 s01 s10 (.inr (.inr (.inl ⟨rfl, rfl⟩))), mul_one]
            · intro τ _ hτ
              have hnot : ¬ IsSwapEntry k₁ k₂ hd h1 h2 τ s10 := by
                simp only [isSwapEntry_def]
                rintro (⟨_, hs⟩ | ⟨_, hs⟩ | ⟨rfl, _⟩ | ⟨_, hs⟩)
                · exact h00_10 hs.symm
                · exact h11_10 hs.symm
                · exact hτ rfl
                · exact h01_10 hs.symm
              rw [hW0 τ s10 hnot, mul_zero]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          · simp only [hσ00, hσ11, hσ01, hσ10, ↓reduceIte]
            refine Finset.sum_eq_zero fun τ _ ↦ ?_
            have hnot : ¬ IsSwapEntry k₁ k₂ hd h1 h2 τ σ := by
              simp only [isSwapEntry_def]
              rintro (⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩)
              · exact hσ00 hs
              · exact hσ11 hs
              · exact hσ10 hs
              · exact hσ01 hs
            rw [hW0 τ σ hnot, mul_zero]
  have hsum4 :
      (∑ σ : TensorIdx d, ∑ τ : TensorIdx d, T σ τ * W τ σ) =
        T s00 s00 + T s11 s11 + T s01 s10 + T s10 s01 := by
    simp_rw [hrow]
    have hsplit : ∀ σ : TensorIdx d,
        (if σ = s00 then T s00 s00 else if σ = s11 then T s11 s11
          else if σ = s01 then T s01 s10 else if σ = s10 then T s10 s01 else 0) =
          (if σ = s00 then T s00 s00 else 0) + (if σ = s11 then T s11 s11 else 0) +
            (if σ = s01 then T s01 s10 else 0) + (if σ = s10 then T s10 s01 else 0) := fun σ ↦ by
      split_ifs <;> simp_all
    simp_rw [hsplit]
    simp [Finset.sum_add_distrib]
  change 0 ≤ RCLike.re (∑ σ : TensorIdx d, ∑ τ : TensorIdx d, T σ τ * W τ σ)
  rw [hsum4]
  let S_rest : Finset (Fin m) := (Finset.univ.erase k₁).erase k₂
  let R : 𝕜 := ∏ k ∈ S_rest, (x k).ofLp ⟨0, hd k⟩ * star ((x k).ofLp ⟨0, hd k⟩)
  have hT_factor : ∀ a₁ b₁ a₂ b₂ : Fin 2,
      T (swapIdx k₁ k₂ hd h1 h2 a₁ b₁) (swapIdx k₁ k₂ hd h1 h2 a₂ b₂) =
        ((x k₁).ofLp (swapIdx k₁ k₂ hd h1 h2 a₁ b₁ k₁) *
            star ((x k₁).ofLp (swapIdx k₁ k₂ hd h1 h2 a₂ b₂ k₁))) *
          ((x k₂).ofLp (swapIdx k₁ k₂ hd h1 h2 a₁ b₁ k₂) *
            star ((x k₂).ofLp (swapIdx k₁ k₂ hd h1 h2 a₂ b₂ k₂))) * R := fun a₁ b₁ a₂ b₂ ↦ by
    dsimp [T]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁)]
    have hk2_mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k₂⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase k₁) _ hk2_mem, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun k hkS ↦ ?_
    have hk2 : k ≠ k₂ := Finset.ne_of_mem_erase hkS
    have hk1 : k ≠ k₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkS)
    rw [swapIdx_apply_of_ne hd h1 h2 a₁ b₁ hk1 hk2, swapIdx_apply_of_ne hd h1 h2 a₂ b₂ hk1 hk2,
      ← RCLike.star_def]
  let i10 : Fin (d k₁) := swapIdx k₁ k₂ hd h1 h2 0 0 k₁
  let i11 : Fin (d k₁) := swapIdx k₁ k₂ hd h1 h2 1 1 k₁
  let i20 : Fin (d k₂) := swapIdx k₁ k₂ hd h1 h2 0 0 k₂
  let i21 : Fin (d k₂) := swapIdx k₁ k₂ hd h1 h2 1 1 k₂
  have hIdxEq :
      swapIdx k₁ k₂ hd h1 h2 0 1 k₁ = i10 ∧ swapIdx k₁ k₂ hd h1 h2 1 0 k₁ = i11 ∧
      swapIdx k₁ k₂ hd h1 h2 1 0 k₂ = i20 ∧ swapIdx k₁ k₂ hd h1 h2 0 1 k₂ = i21 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Fin.ext <;> simp [i10, i11, i20, i21, hk]
  let u₀ := (x k₁).ofLp i10
  let u₁ := (x k₁).ofLp i11
  let v₀ := (x k₂).ofLp i20
  let v₁ := (x k₂).ofLp i21
  have hR_real : R = ((∏ k ∈ S_rest, ‖(x k).ofLp ⟨0, hd k⟩‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [R, RCLike.ofReal_prod, RCLike.ofReal_pow]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [RCLike.star_def, RCLike.mul_conj]
  let q : 𝕜 := u₀ * star v₀ + u₁ * star v₁
  have hsum_fac :
      T s00 s00 + T s11 s11 + T s01 s10 + T s10 s01 = (q * star q) * R := by
    rw [hT_factor 0 0 0 0, hT_factor 1 1 1 1, hT_factor 0 1 1 0, hT_factor 1 0 0 1]
    simp only [hIdxEq.1, hIdxEq.2.1, hIdxEq.2.2.1, hIdxEq.2.2.2, show swapIdx k₁ k₂ hd h1 h2 0 0 k₁
      = i10 from rfl, show swapIdx k₁ k₂ hd h1 h2 1 1 k₁ = i11 from rfl,
      show swapIdx k₁ k₂ hd h1 h2 0 0 k₂ = i20 from rfl,
      show swapIdx k₁ k₂ hd h1 h2 1 1 k₂ = i21 from rfl]
    change (u₀ * star u₀) * (v₀ * star v₀) * R + (u₁ * star u₁) * (v₁ * star v₁) * R +
        (u₀ * star u₁) * (v₁ * star v₀) * R + (u₁ * star u₀) * (v₀ * star v₁) * R =
      (q * star q) * R
    have hqs : star q = v₀ * star u₀ + v₁ * star u₁ := by
      rw [show q = u₀ * star v₀ + u₁ * star v₁ from rfl, star_add, star_mul, star_mul,
        star_star, star_star]
    rw [hqs]
    dsimp [q]
    ring
  rw [hsum_fac, hR_real]
  have hq : q * star q = ((‖q‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
  rw [hq, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun k _ ↦ sq_nonneg _)

private lemma not_posSemidef_of_swap_entries {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {d : Fin m → ℕ}
    {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂) (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂)
    {W : Matrix (TensorIdx d) (TensorIdx d) 𝕜}
    (hW1 : ∀ σ τ, IsSwapEntry k₁ k₂ hd h1 h2 σ τ → W σ τ = 1)
    (hW0 : ∀ σ τ, ¬ IsSwapEntry k₁ k₂ hd h1 h2 σ τ → W σ τ = 0) : ¬ W.PosSemidef := by
  classical
  intro hpsd
  let s01 := swapIdx k₁ k₂ hd h1 h2 0 1
  let s10 := swapIdx k₁ k₂ hd h1 h2 1 0
  have hinj := swapIdx_injective hk hd h1 h2
  have hne_pair : ∀ p q : Fin 2 × Fin 2, p ≠ q →
      swapIdx k₁ k₂ hd h1 h2 p.1 p.2 ≠ swapIdx k₁ k₂ hd h1 h2 q.1 q.2 :=
    fun _ _ hpq h ↦ hpq (hinj h)
  have hnot01 : ¬ IsSwapEntry k₁ k₂ hd h1 h2 s01 s01 := by
    simp only [isSwapEntry_def]
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
    · exact hne_pair (0, 1) (0, 0) (by decide) h
    · exact hne_pair (0, 1) (1, 1) (by decide) h
    · exact hne_pair (0, 1) (1, 0) (by decide) h
    · exact hne_pair (0, 1) (1, 0) (by decide) h
  have hnot10 : ¬ IsSwapEntry k₁ k₂ hd h1 h2 s10 s10 := by
    simp only [isSwapEntry_def]
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
    · exact hne_pair (1, 0) (0, 0) (by decide) h
    · exact hne_pair (1, 0) (1, 1) (by decide) h
    · exact hne_pair (1, 0) (0, 1) (by decide) h
    · exact hne_pair (1, 0) (0, 1) (by decide) h
  let u : TensorIdx d → 𝕜 := Pi.single s01 1 - Pi.single s10 1
  have hnn : 0 ≤ RCLike.re (star u ⬝ᵥ W.mulVec u) :=
    (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg u)).1
  have hmul : ∀ σ : TensorIdx d, W.mulVec u σ = W σ s01 - W σ s10 := fun σ ↦ by
    simp only [Matrix.mulVec, dotProduct, u, Pi.sub_apply, Pi.single_apply, mul_sub,
      mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    simp
  have hval : star u ⬝ᵥ W.mulVec u = (-2 : 𝕜) := by
    have hdot : star u ⬝ᵥ W.mulVec u =
        (W s01 s01 - W s01 s10) - (W s10 s01 - W s10 s10) := by
      simp only [dotProduct, hmul, u, Pi.star_apply, Pi.sub_apply, Pi.single_apply,
        apply_ite star, star_sub, star_one, star_zero, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib]
      simp
    rw [hdot, hW0 s01 s01 hnot01, hW0 s10 s10 hnot10,
      hW1 s01 s10 (.inr (.inr (.inl ⟨rfl, rfl⟩))),
      hW1 s10 s01 (.inr (.inr (.inr ⟨rfl, rfl⟩)))]
    norm_num
  rw [hval, show (-2 : 𝕜) = ((-2 : ℝ) : 𝕜) from by push_cast; rfl, RCLike.ofReal_re] at hnn
  linarith

/-- The real swap witness belongs to `ProperCone.innerDual (realPsdtCone d : Set _)`. -/
theorem realSwapWitness_mem_innerDual {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m}
    (hk : k₁ ≠ k₂) (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) :
    realSwapWitness k₁ k₂ hd h1 h2 ∈
      ProperCone.innerDual (realPsdtCone d : Set (RealTensorSpace d)) := by
  rw [mem_innerDual_realPsdtCone_iff]
  intro x
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, toMatrix_realProdTensor_apply]
  exact swap_trace_nonneg_of_entries hk hd h1 h2
    (fun _ _ h ↦ toMatrix_realSwapWitness_of_mem hd h1 h2 h)
    (fun _ _ h ↦ toMatrix_realSwapWitness_of_not_mem hd h1 h2 h) x

/-- The real swap witness does not belong to `realPsdtCone d` when `k₁ ≠ k₂` and `2 ≤ d k₁, d k₂`.
-/
theorem realSwapWitness_not_mem_realPsdtCone {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m}
    (hk : k₁ ≠ k₂) (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) :
    realSwapWitness k₁ k₂ hd h1 h2 ∉ realPsdtCone d := by
  intro hmem
  exact not_posSemidef_of_swap_entries hk hd h1 h2
    (fun _ _ h ↦ toMatrix_realSwapWitness_of_mem hd h1 h2 h)
    (fun _ _ h ↦ toMatrix_realSwapWitness_of_not_mem hd h1 h2 h)
    (realPsdtCone_le_psdCone d hmem)

/-- The complex Hermitian swap witness belongs to `ProperCone.innerDual (hermPsdtCone d : Set _)`.
-/
theorem hermSwapWitness_mem_innerDual {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m}
    (hk : k₁ ≠ k₂) (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) :
    hermSwapWitness k₁ k₂ hd h1 h2 ∈
      ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) := by
  rw [mem_innerDual_hermPsdtCone_iff]
  intro x
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, toMatrix_hermProdTensor_apply]
  exact swap_trace_nonneg_of_entries hk hd h1 h2
    (fun _ _ h ↦ toMatrix_hermSwapWitness_of_mem hd h1 h2 h)
    (fun _ _ h ↦ toMatrix_hermSwapWitness_of_not_mem hd h1 h2 h) x

/-- The complex Hermitian swap witness does not belong to `hermPsdtCone d` when `k₁ ≠ k₂` and
`2 ≤ d k₁, d k₂`. -/
theorem hermSwapWitness_not_mem_hermPsdtCone {m : ℕ} {d : Fin m → ℕ} {k₁ k₂ : Fin m}
    (hk : k₁ ≠ k₂) (hd : ∀ k, 0 < d k) (h1 : 2 ≤ d k₁) (h2 : 2 ≤ d k₂) :
    hermSwapWitness k₁ k₂ hd h1 h2 ∉ hermPsdtCone d := by
  intro hmem
  exact not_posSemidef_of_swap_entries hk hd h1 h2
    (fun _ _ h ↦ toMatrix_hermSwapWitness_of_mem hd h1 h2 h)
    (fun _ _ h ↦ toMatrix_hermSwapWitness_of_not_mem hd h1 h2 h)
    (hermPsdtCone_le_hermPsdCone d hmem)

/-- Exact characterization of strict dual-cone inclusion for `realPsdtCone d`:
`realPsdtCone d < ProperCone.innerDual (realPsdtCone d : Set _)` holds iff all modes are positive
and at least two distinct modes have dimension `≥ 2`. -/
theorem realPsdtCone_lt_innerDual_iff {m : ℕ} (d : Fin m → ℕ) :
    realPsdtCone d < ProperCone.innerDual (realPsdtCone d : Set (RealTensorSpace d)) ↔
      (∀ k, 0 < d k) ∧ ∃ k₁ k₂ : Fin m, k₁ ≠ k₂ ∧ 2 ≤ d k₁ ∧ 2 ≤ d k₂ := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hd, k₁, k₂, hk, h1, h2⟩ ↦ ?_⟩
  · have hnot : ¬ (¬ ∃ k₁ k₂ : Fin m, k₁ ≠ k₂ ∧ 2 ≤ d k₁ ∧ 2 ≤ d k₂) := fun h ↦ by
      have hsd := (isSelfDual_realPsdtCone_of_not_two_ge_two d h).innerDual_eq
      rw [hsd] at hlt
      exact lt_irrefl _ hlt
    push Not at hnot
    refine ⟨fun k₀ ↦ ?_, hnot⟩
    by_contra! hk₀
    have h0 : d k₀ = 0 := by omega
    have : IsEmpty (Fin (d k₀)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    have : IsEmpty (TensorIdx d) := ⟨fun σ ↦ IsEmpty.false (σ k₀)⟩
    have hEq : ProperCone.innerDual (realPsdtCone d : Set (RealTensorSpace d)) =
        realPsdtCone d := by
      ext w; exact ⟨fun _ ↦ Subsingleton.elim w 0 ▸ (realPsdtCone d).zero_mem,
        fun hw ↦ realPsdtCone_le_innerDual d hw⟩
    rw [hEq] at hlt
    exact lt_irrefl _ hlt
  · refine lt_of_le_of_ne (realPsdtCone_le_innerDual d) fun heq ↦ ?_
    have hmem := realSwapWitness_mem_innerDual hk hd h1 h2
    rw [← heq] at hmem
    exact realSwapWitness_not_mem_realPsdtCone hk hd h1 h2 hmem

/-- Exact characterization of strict dual-cone inclusion for `hermPsdtCone d`:
`hermPsdtCone d < ProperCone.innerDual (hermPsdtCone d : Set _)` holds iff all modes are positive
and at least two distinct modes have dimension `≥ 2`. -/
theorem hermPsdtCone_lt_innerDual_iff {m : ℕ} (d : Fin m → ℕ) :
    hermPsdtCone d < ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) ↔
      (∀ k, 0 < d k) ∧ ∃ k₁ k₂ : Fin m, k₁ ≠ k₂ ∧ 2 ≤ d k₁ ∧ 2 ≤ d k₂ := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hd, k₁, k₂, hk, h1, h2⟩ ↦ ?_⟩
  · have hnot : ¬ (¬ ∃ k₁ k₂ : Fin m, k₁ ≠ k₂ ∧ 2 ≤ d k₁ ∧ 2 ≤ d k₂) := fun h ↦ by
      have hsd := (isSelfDual_hermPsdtCone_of_not_two_ge_two d h).innerDual_eq
      rw [hsd] at hlt
      exact lt_irrefl _ hlt
    push Not at hnot
    refine ⟨fun k₀ ↦ ?_, hnot⟩
    by_contra! hk₀
    have h0 : d k₀ = 0 := by omega
    have : IsEmpty (Fin (d k₀)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    have : IsEmpty (TensorIdx d) := ⟨fun σ ↦ IsEmpty.false (σ k₀)⟩
    have hEq : ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) =
        hermPsdtCone d := by
      ext w; exact ⟨fun _ ↦ Subsingleton.elim w 0 ▸ (hermPsdtCone d).zero_mem,
        fun hw ↦ hermPsdtCone_le_innerDual d hw⟩
    rw [hEq] at hlt
    exact lt_irrefl _ hlt
  · refine lt_of_le_of_ne (hermPsdtCone_le_innerDual d) fun heq ↦ ?_
    have hmem := hermSwapWitness_mem_innerDual hk hd h1 h2
    rw [← heq] at hmem
    exact hermSwapWitness_not_mem_hermPsdtCone hk hd h1 h2 hmem

/-! ### Entanglement witnesses, metric projection separation, and Bell witness -/

/-- `y` is an entanglement witness certifying entanglement of `ρ` if `y` lies in the dual cone
`ProperCone.innerDual (hermPsdtCone d)` and satisfies `inner ℝ y ρ < 0`. -/
@[expose] def IsEntanglementWitnessFor {m : ℕ} {d : Fin m → ℕ} (y ρ : HermTensorSpace d) : Prop :=
  y ∈ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) ∧ inner ℝ y ρ < 0

/-- Definitional formula for `Papers.arxiv_2511_05258.IsEntanglementWitnessFor`. -/
lemma isEntanglementWitnessFor_def {m : ℕ} {d : Fin m → ℕ} (y ρ : HermTensorSpace d) :
    IsEntanglementWitnessFor y ρ =
      (y ∈ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) ∧ inner ℝ y ρ < 0) :=
  by rfl

/-- Characterization of `Papers.arxiv_2511_05258.IsEntanglementWitnessFor`. -/
@[simp, grind =] lemma isEntanglementWitnessFor_iff {m : ℕ} {d : Fin m → ℕ}
    (y ρ : HermTensorSpace d) :
    IsEntanglementWitnessFor y ρ ↔
      y ∈ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) ∧ inner ℝ y ρ < 0 :=
  by exact .rfl

/-- Any entanglement witness for `ρ` certifies that `ρ` is not separable (`ρ ∉ separableStates d`).
-/
theorem not_mem_separableStates_of_witness {m : ℕ} {d : Fin m → ℕ} {y ρ : HermTensorSpace d}
    (hW : IsEntanglementWitnessFor y ρ) : ρ ∉ separableStates d := by
  intro hsep
  have hnn : 0 ≤ inner ℝ y ρ := by
    rw [real_inner_comm]
    exact ProperCone.mem_innerDual.mp hW.1 hsep.1
  linarith [hW.2]

/-- Every state `ρ : HermTensorSpace d` has a closest separable state `σ ∈ separableStates d` in
the Frobenius norm whenever all subsystem dimensions are positive. -/
theorem exists_closestSeparableState {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k)
    (ρ : HermTensorSpace d) :
    ∃ σ ∈ separableStates d, ∀ s ∈ separableStates d, ‖ρ - σ‖ ≤ ‖ρ - s‖ :=
  (isCompact_separableStates d).exists_isMinOn
    ⟨maximallyMixedState d, maximallyMixedState_mem_separableStates hd⟩
    (continuous_const.sub continuous_id).norm.continuousOn

/-- Explicit metric-projection entanglement witness `σ - ρ + ⟨σ, ρ - σ⟩ Id` formed from a
target state `ρ` and its closest separable state `σ`. -/
noncomputable def metricProjWitness {m : ℕ} {d : Fin m → ℕ} (ρ σ : HermTensorSpace d) :
    HermTensorSpace d :=
  σ - ρ + (inner ℝ σ (ρ - σ)) • hermId d

/-- Definitional formula for `Papers.arxiv_2511_05258.metricProjWitness`. -/
lemma metricProjWitness_def {m : ℕ} {d : Fin m → ℕ} (ρ σ : HermTensorSpace d) :
    metricProjWitness ρ σ = σ - ρ + (inner ℝ σ (ρ - σ)) • hermId d :=
  by rfl

private lemma inner_sub_closest_le_zero {m : ℕ} {d : Fin m → ℕ}
    {ρ σ : HermTensorSpace d} (hσ : σ ∈ separableStates d)
    (hmin : ∀ s ∈ separableStates d, ‖ρ - σ‖ ≤ ‖ρ - s‖)
    {s : HermTensorSpace d} (hs : s ∈ separableStates d) :
    inner ℝ (ρ - σ) (s - σ) ≤ 0 := by
  by_contra! hpos
  let a : ℝ := inner ℝ (ρ - σ) (s - σ)
  let b : ℝ := ‖s - σ‖ ^ 2
  have hb1 : 0 < b + 1 := by positivity
  let t : ℝ := min 1 (a / (b + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hb1)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_le_frac : t ≤ a / (b + 1) := min_le_right _ _
  let s_t : HermTensorSpace d := (1 - t) • σ + t • s
  have hst_mem : s_t ∈ separableStates d :=
    convex_separableStates d hσ hs (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
  have hnorm_le : ‖ρ - σ‖ ^ 2 ≤ ‖ρ - s_t‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmin s_t hst_mem) 2
  have hdiff_eq : ρ - s_t = (ρ - σ) - t • (s - σ) := by
    dsimp [s_t]; module
  rw [hdiff_eq] at hnorm_le
  nth_rw 2 [norm_sub_sq_real] at hnorm_le
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right, mul_pow] at hnorm_le
  have htb : t * (b + 1) ≤ a := (le_div_iff₀ hb1).mp ht_le_frac
  have h1 : t * b < a := by nlinarith [ht_pos]
  have hquad : t ^ 2 * b < 2 * t * a := by
    calc t ^ 2 * b = t * (t * b) := by ring
      _ < t * a := mul_lt_mul_of_pos_left h1 ht_pos
      _ ≤ 2 * t * a := by nlinarith [ht_pos, hpos]
  dsimp only [a, b] at hquad
  nlinarith

/-- If `σ` minimizes Frobenius distance to `ρ` over `separableStates d`, then
`metricProjWitness ρ σ` lies in `ProperCone.innerDual (hermPsdtCone d : Set _)`. -/
theorem metricProjWitness_mem_innerDual {m : ℕ} {d : Fin m → ℕ}
    {ρ σ : HermTensorSpace d} (hσ : σ ∈ separableStates d)
    (hmin : ∀ s ∈ separableStates d, ‖ρ - σ‖ ≤ ‖ρ - s‖) :
    metricProjWitness ρ σ ∈ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) := by
  have hsep : ∀ s ∈ separableStates d, 0 ≤ inner ℝ (metricProjWitness ρ σ) s := fun s hs ↦ by
    have hle := inner_sub_closest_le_zero hσ hmin hs
    rw [metricProjWitness_def, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_hermId_left, hs.2, Complex.one_re, mul_one]
    have hre : inner ℝ (σ - ρ) s + inner ℝ σ (ρ - σ) = -inner ℝ (ρ - σ) (s - σ) := by
      have h1 : inner ℝ σ ρ = inner ℝ ρ σ := real_inner_comm _ _
      simp only [inner_sub_left, inner_sub_right, h1]
      ring
    linarith
  rw [mem_innerDual_hermPsdtCone_iff]
  intro x
  rcases hermProdTensor_eq_norm_smul x with ⟨_, h0⟩ | ⟨u, hu, hxu⟩
  · rw [h0, inner_zero_left]
  · have hu_sep : hermProdTensor u ∈ separableStates d :=
      ⟨hermProdTensor_mem_hermPsdtCone u, (hermProdTensor_mem_densitySet hu).2⟩
    have h0 := hsep (hermProdTensor u) hu_sep
    rw [hxu, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ sq_nonneg _) h0

/-- For any entangled density matrix `ρ ∈ densitySet (TensorIdx d) \ separableStates d` and any
separable state `σ ∈ separableStates d`, `inner ℝ (metricProjWitness ρ σ) ρ = -‖σ - ρ‖ ^ 2 < 0`.
-/
theorem inner_metricProjWitness_self_neg {m : ℕ} {d : Fin m → ℕ}
    {ρ σ : HermTensorSpace d} (hρ : ρ ∈ densitySet (TensorIdx d)) (hnot : ρ ∉ separableStates d)
    (hσ : σ ∈ separableStates d) :
    inner ℝ (metricProjWitness ρ σ) ρ = -‖σ - ρ‖ ^ 2 ∧ inner ℝ (metricProjWitness ρ σ) ρ < 0 := by
  have hne : σ - ρ ≠ 0 := fun h0 ↦ hnot (sub_eq_zero.mp h0 ▸ hσ)
  have heq : inner ℝ (metricProjWitness ρ σ) ρ = -‖σ - ρ‖ ^ 2 := by
    rw [metricProjWitness_def, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_hermId_left, hρ.2, Complex.one_re, mul_one, ← real_inner_self_eq_norm_sq]
    have h1 : inner ℝ σ ρ = inner ℝ ρ σ := real_inner_comm _ _
    simp only [inner_sub_left, inner_sub_right, h1]
    ring
  refine ⟨heq, ?_⟩
  rw [heq, neg_lt_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Every non-separable density matrix `ρ ∈ densitySet (TensorIdx d) \ separableStates d` admits an
explicit metric-projection entanglement witness (`σ - ρ + ⟨σ, ρ - σ⟩ Id`). -/
theorem exists_entanglementWitness_of_not_mem_separableStates {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ k, 0 < d k) {ρ : HermTensorSpace d} (hρ : ρ ∈ densitySet (TensorIdx d))
    (hnot : ρ ∉ separableStates d) :
    ∃ σ ∈ separableStates d, IsEntanglementWitnessFor (metricProjWitness ρ σ) ρ := by
  obtain ⟨σ, hσ, hmin⟩ := exists_closestSeparableState hd ρ
  refine ⟨σ, hσ, metricProjWitness_mem_innerDual hσ hmin,
    (inner_metricProjWitness_self_neg hρ hnot hσ).2⟩

/-- Explicit Bell entanglement witness `I - 2 |Φ⁺⟩⟨Φ⁺|` in `HermTensorSpace (fun _ : Fin 2 ↦ 2)`.
-/
noncomputable def bellWitness : HermTensorSpace (fun _ : Fin 2 ↦ 2) :=
  hermId (fun _ : Fin 2 ↦ 2) - (2 : ℝ) • bellState

/-- Definitional formula for `Papers.arxiv_2511_05258.bellWitness`. -/
lemma bellWitness_def :
    bellWitness = hermId (fun _ : Fin 2 ↦ 2) - (2 : ℝ) • bellState := by rfl

private lemma sum_tensorIdx_two {α : Type*} [AddCommMonoid α]
    (f : TensorIdx (fun _ : Fin 2 ↦ 2) → α) :
    ∑ σ : TensorIdx (fun _ : Fin 2 ↦ 2), f σ =
      f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ TensorIdx (fun _ : Fin 2 ↦ 2) :=
    { toFun p := ![p.1, p.2]
      invFun σ := (σ 0, σ 1)
      left_inv _ := rfl
      right_inv σ := funext fun k ↦ by fin_cases k <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, add_assoc]
  rfl

private lemma ghzVec_two_vals :
    (ghzVec 2).ofLp ![0, 0] = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ∧
    (ghzVec 2).ofLp ![0, 1] = 0 ∧
    (ghzVec 2).ofLp ![1, 0] = 0 ∧
    (ghzVec 2).ofLp ![1, 1] = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ghzVec_apply]
  · rw [ghzVec_apply, ite_eq_right_iff]
    rintro (h | h)
    · have := h 1; simp at this
    · have := h 0; simp at this
  · rw [ghzVec_apply, ite_eq_right_iff]
    rintro (h | h)
    · have := h 0; simp at this
    · have := h 1; simp at this
  · simp [ghzVec_apply]

private lemma inner_prod_bellState (x : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    inner ℝ (hermProdTensor x) bellState =
      (1 / 2 : ℝ) * ‖(x 0).ofLp 0 * (x 1).ofLp 0 + (x 0).ofLp 1 * (x 1).ofLp 1‖ ^ 2 := by
  have hbell : bellState = Matrix.HermFrobenius.outerSelf (ghzVec 2) := ghzState_def 2
  rw [hbell, Matrix.HermFrobenius.inner_outerSelf_eq]
  simp only [dotProduct, Matrix.mulVec, toMatrix_hermProdTensor_apply, Fin.prod_univ_two,
    Finset.mul_sum]
  simp only [sum_tensorIdx_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.star_apply, ghzVec_two_vals.1, ghzVec_two_vals.2.1, ghzVec_two_vals.2.2.1,
    ghzVec_two_vals.2.2.2, star_zero, mul_zero, zero_mul, add_zero]
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set a₀ : ℂ := (x 0).ofLp 0 * (x 1).ofLp 0
  set a₁ : ℂ := (x 0).ofLp 1 * (x 1).ofLp 1
  have hc_real : star c = c := by simp [c]
  have hc_sq : c * c = ((1 / 2 : ℝ) : ℂ) := by
    dsimp [c]
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hre_rhs :
      (1 / 2 : ℝ) * ‖a₀ + a₁‖ ^ 2 = ((c * c) * ((a₀ + a₁) * star (a₀ + a₁))).re := by
    have hconj : (a₀ + a₁) * star (a₀ + a₁) = ((‖a₀ + a₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hc_sq, hconj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre_rhs]
  congr 1
  rw [hc_real]
  have hs0 : star a₀ = star ((x 0).ofLp 0) * star ((x 1).ofLp 0) := by
    rw [show a₀ = (x 0).ofLp 0 * (x 1).ofLp 0 from rfl, star_mul, mul_comm]
  have hs1 : star a₁ = star ((x 0).ofLp 1) * star ((x 1).ofLp 1) := by
    rw [show a₁ = (x 0).ofLp 1 * (x 1).ofLp 1 from rfl, star_mul, mul_comm]
  rw [star_add, hs0, hs1]
  dsimp [a₀, a₁]
  ring

/-- `bellWitness` belongs to `ProperCone.innerDual (hermPsdtCone (fun _ : Fin 2 ↦ 2) : Set _)`.
-/
theorem bellWitness_mem_innerDual :
    bellWitness ∈ ProperCone.innerDual
      (hermPsdtCone (fun _ : Fin 2 ↦ 2) : Set (HermTensorSpace (fun _ : Fin 2 ↦ 2))) := by
  rw [mem_innerDual_hermPsdtCone_iff]
  intro x
  have hcomm : inner ℝ (hermProdTensor x) (hermId (fun _ : Fin 2 ↦ 2)) =
      inner ℝ (hermId (fun _ : Fin 2 ↦ 2)) (hermProdTensor x) := real_inner_comm _ _
  rw [bellWitness_def, inner_sub_right, inner_smul_right, hcomm, inner_hermId_left,
    trace_toMatrix_hermProdTensor, Fin.prod_univ_two, ← Complex.ofReal_mul, Complex.ofReal_re,
    inner_prod_bellState]
  have hlag :
      ‖(x 0).ofLp 0 * (x 1).ofLp 0 + (x 0).ofLp 1 * (x 1).ofLp 1‖ ^ 2 +
        ‖(x 0).ofLp 0 * star ((x 1).ofLp 1) - (x 0).ofLp 1 * star ((x 1).ofLp 0)‖ ^ 2 =
      ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 := by
    have hx0 : ‖x 0‖ ^ 2 = ‖(x 0).ofLp 0‖ ^ 2 + ‖(x 0).ofLp 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hx1 : ‖x 1‖ ^ 2 = ‖(x 1).ofLp 0‖ ^ 2 + ‖(x 1).ofLp 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [hx0, hx1]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  linarith [sq_nonneg ‖(x 0).ofLp 0 * star ((x 1).ofLp 1) - (x 0).ofLp 1 * star ((x 1).ofLp 0)‖]

/-- `bellWitness` is an entanglement witness for `bellState`. -/
theorem bellWitness_isEntanglementWitness : IsEntanglementWitnessFor bellWitness bellState := by
  refine ⟨bellWitness_mem_innerDual, ?_⟩
  have hbell_sq : inner ℝ bellState bellState = 1 := by
    have hbell : bellState = Matrix.HermFrobenius.outerSelf (ghzVec 2) := ghzState_def 2
    rw [hbell, Matrix.HermFrobenius.inner_outerSelf_eq]
    simp only [dotProduct, Matrix.mulVec, Matrix.HermFrobenius.toMatrix_outerSelf,
      Matrix.vecMulVec_apply, Pi.star_apply]
    simp only [sum_tensorIdx_two, ghzVec_two_vals.1, ghzVec_two_vals.2.1, ghzVec_two_vals.2.2.1,
      ghzVec_two_vals.2.2.2, star_zero, mul_zero, zero_mul, add_zero]
    set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hc_real : star c = c := by simp [c]
    have hc_sq : c * c = ((1 / 2 : ℝ) : ℂ) := by
      dsimp [c]
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [show (1 : ℝ) = ((1 : ℂ)).re from Complex.one_re.symm]
    congr 1
    rw [hc_real]
    calc _ = 4 * ((c * c) * (c * c)) := by ring
      _ = 4 * (((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) := by rw [hc_sq]
      _ = (1 : ℂ) := by norm_num
  have htr : inner ℝ (hermId (fun _ : Fin 2 ↦ 2)) bellState = 1 := by
    rw [inner_hermId_left, (ghzState_mem_densitySet (by decide : 0 < 2)).2, Complex.one_re]
  rw [bellWitness_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real, htr, hbell_sq]
  norm_num

/-- The bipartite Bell state `bellState` is entangled (`∉ separableStates (fun _ : Fin 2 ↦ 2)`).
-/
theorem bellState_not_mem_separableStates :
    bellState ∉ separableStates (fun _ : Fin 2 ↦ 2) :=
  not_mem_separableStates_of_witness bellWitness_isEntanglementWitness

attribute [nolint defsWithUnderscore]
  singleModeIdxEquiv swapIdx IsSwapEntry realSwapWitness hermSwapWitness
  IsEntanglementWitnessFor metricProjWitness bellWitness

end Papers.arxiv_2511_05258
