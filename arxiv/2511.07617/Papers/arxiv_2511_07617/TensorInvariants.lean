module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "The three kinds of
   three-qubit entanglement", arXiv:2511.07617 (v3), https://arxiv.org/abs/2511.07617v3, DOI:
   https://doi.org/10.22331/q-2026-10-22-2242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07617.TensorActions

/-!
# Three-Qubit Tensor Invariants, Covariances, and Vanishing Laws

Establishes transformation laws, permutation covariances, positive homogeneity, and
$\mathrm{LGL}/\mathrm{LSL}$ vanishing invariance for the quadratic tensors $\gamma_a$, bipartite
concurrences $c_{a|bc}$, quartic form $q$, three-tangle $\tau$, cubic tensor $T$, and
$W$-entanglement measure $\omega$.

## Main declarations

- Quadratic tensors & concurrences: `quadTensor_symm`, `quadTensor_localAction`,
  `quadTensor_permAction`, `quadTensor_permAction_apply`, `quadTensor_smul`,
  `concurrence_nonneg`, `concurrence_permAction`, `concurrence_permAction_apply`,
  `concurrence_lu_invariant`, `concurrence_smul`, `concurrence_real_smul`,
  `concurrence_eq_zero_iff`, `concurrence_lgl_eq_zero_iff`, `concurrence_lsl_eq_zero_iff`
- Quartic form & three-tangle: `quarticForm_eq_neg_two_cayleyHyperdet`,
  `quarticForm_eq_twoQubitQuadForm_quadTensor`, `quarticForm_eq_form2`, `quarticForm_eq_form3`,
  `quarticForm_localAction`, `quarticForm_permAction`, `quarticForm_smul`, `threeTangle_nonneg`,
  `threeTangle_eq_four_norm_hyperdet`, `threeTangle_localAction`, `threeTangle_lu_invariant`,
  `threeTangle_lsl_invariant`, `threeTangle_permAction`, `threeTangle_smul`,
  `threeTangle_real_smul`, `threeTangle_lgl_eq_zero_iff`
- Cubic tensor & W-measure: `cubicTensor_eq_form2`, `cubicTensor_eq_form3`,
  `cubicTensor_localAction`, `cubicTensor_permAction`, `cubicTensor_smul`, `wMeasure_nonneg`,
  `wMeasure_lu_invariant`, `wMeasure_permAction`, `wMeasure_smul`, `wMeasure_real_smul`,
  `wMeasure_lgl_eq_zero_iff`, `wMeasure_lsl_eq_zero_iff`

## Source correspondence

Corresponds to `3qbW.tex` (`arXiv:2511.07617v3`), Section 2
(`\\label{sec:3qb}`, lines 360--500 and 533) and Section 3 (lines 625--629).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2511_07617

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma sum_swap2_2 (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, f a b c d) =
      ∑ c : Fin 2, ∑ d : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, f a b c d := by
  simp [Fin.sum_univ_two]; ring

private lemma swap_01_zero : Equiv.swap (0 : Fin 3) 1 0 = 1 := rfl
private lemma swap_01_one : Equiv.swap (0 : Fin 3) 1 1 = 0 := rfl
private lemma swap_01_two : Equiv.swap (0 : Fin 3) 1 2 = 2 := rfl
private lemma swap_02_zero : Equiv.swap (0 : Fin 3) 2 0 = 2 := rfl
private lemma swap_02_one : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
private lemma swap_02_two : Equiv.swap (0 : Fin 3) 2 2 = 0 := rfl
private lemma swap_12_zero : Equiv.swap (1 : Fin 3) 2 0 = 0 := rfl
private lemma swap_12_one : Equiv.swap (1 : Fin 3) 2 1 = 2 := rfl
private lemma swap_12_two : Equiv.swap (1 : Fin 3) 2 2 = 1 := rfl

/-! ### 1. Quadratic Tensors and Bipartite Concurrences -/

/-- Symmetry $\gamma_a(\psi)^{ij} = \gamma_a(\psi)^{ji}$ of the quadratic tensors. -/
theorem quadTensor_symm (a : Fin 3) (ψ : ThreeQubitVec) (i j : Fin 2) :
    (quadTensor a ψ).ofLp (i, j) = (quadTensor a ψ).ofLp (j, i) := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [quadTensor_zero_apply, quadTensor_one_apply, quadTensor_two_apply, Fin.sum_univ_two] <;>
    ring

private lemma quadTensor_zero_compact (ψ : ThreeQubitVec) (i i' : Fin 2) :
    (quadTensor 0 ψ).ofLp (i, i') =
      ψ.ofLp (idx₃ i 0 0) * ψ.ofLp (idx₃ i' 1 1) -
        ψ.ofLp (idx₃ i 0 1) * ψ.ofLp (idx₃ i' 1 0) -
        ψ.ofLp (idx₃ i 1 0) * ψ.ofLp (idx₃ i' 0 1) +
        ψ.ofLp (idx₃ i 1 1) * ψ.ofLp (idx₃ i' 0 0) := by
  rw [quadTensor_zero_apply]
  simp only [Fin.sum_univ_two, epsilon_zero_zero, epsilon_zero_one, epsilon_one_zero,
    epsilon_one_one]
  ring

private lemma quadTensor_one_compact (ψ : ThreeQubitVec) (j j' : Fin 2) :
    (quadTensor 1 ψ).ofLp (j, j') =
      ψ.ofLp (idx₃ 0 j 0) * ψ.ofLp (idx₃ 1 j' 1) -
        ψ.ofLp (idx₃ 0 j 1) * ψ.ofLp (idx₃ 1 j' 0) -
        ψ.ofLp (idx₃ 1 j 0) * ψ.ofLp (idx₃ 0 j' 1) +
        ψ.ofLp (idx₃ 1 j 1) * ψ.ofLp (idx₃ 0 j' 0) := by
  rw [quadTensor_one_apply]
  simp only [Fin.sum_univ_two, epsilon_zero_zero, epsilon_zero_one, epsilon_one_zero,
    epsilon_one_one]
  ring

private lemma quadTensor_two_compact (ψ : ThreeQubitVec) (k k' : Fin 2) :
    (quadTensor 2 ψ).ofLp (k, k') =
      ψ.ofLp (idx₃ 0 0 k) * ψ.ofLp (idx₃ 1 1 k') -
        ψ.ofLp (idx₃ 0 1 k) * ψ.ofLp (idx₃ 1 0 k') -
        ψ.ofLp (idx₃ 1 0 k) * ψ.ofLp (idx₃ 0 1 k') +
        ψ.ofLp (idx₃ 1 1 k) * ψ.ofLp (idx₃ 0 0 k') := by
  rw [quadTensor_two_apply]
  simp only [Fin.sum_univ_two, epsilon_zero_zero, epsilon_zero_one, epsilon_one_zero,
    epsilon_one_one]
  ring

/-- Local transformation law for the quadratic tensors $\gamma_a$:
$\gamma_a((A_0 \otimes A_1 \otimes A_2)|\psi\rangle) = \det(A_b)\det(A_c)\,(A_a \otimes A_a)
|\gamma_a(\psi)\rangle$. -/
theorem quadTensor_localAction (a : Fin 3) (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ThreeQubitVec) :
    quadTensor a (localAction A ψ) =
      ((A (otherPair a).1).det * (A (otherPair a).2).det) •
        localAction₂ (A a) (A a) (quadTensor a ψ) := by
  have hA : localAction A ψ = localAction (singleLocalOp 0 (A 0))
      (localAction (singleLocalOp 1 (A 1)) (localAction (singleLocalOp 2 (A 2)) ψ)) := by
    rw [← localAction_mul, ← localAction_mul]
    congr 1; funext x; fin_cases x <;> simp
  rcases fin3_cases a with rfl | rfl | rfl
  · have h0 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
        quadTensor 0 (localAction (singleLocalOp 0 M) φ) = localAction₂ M M (quadTensor 0 φ) := by
      refine PiLp.ext fun ⟨i, i'⟩ ↦ ?_
      simp only [quadTensor_zero_apply, localAction₂_apply, Fintype.sum_prod_type]
      simp_rw [mul_assoc, sum_two_epsilon, localAction_singleLocalOp_zero, Fin.sum_univ_two]; ring
    have h1 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
        quadTensor 0 (localAction (singleLocalOp 1 M) φ) = M.det • quadTensor 0 φ := by
      refine PiLp.ext fun ⟨i, i'⟩ ↦ ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, quadTensor_zero_apply,
        Matrix.det_fin_two]
      simp_rw [mul_assoc, sum_two_epsilon, localAction_singleLocalOp_one, Fin.sum_univ_two]; ring
    have h2 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
        quadTensor 0 (localAction (singleLocalOp 2 M) φ) = M.det • quadTensor 0 φ := by
      refine PiLp.ext fun ⟨i, i'⟩ ↦ ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, quadTensor_zero_apply,
        Matrix.det_fin_two]
      simp_rw [mul_assoc, sum_two_epsilon, localAction_singleLocalOp_two, Fin.sum_univ_two]; ring
    rw [hA, h0, h1, h2, localAction₂_smul, localAction₂_smul, smul_smul, otherPair_zero]
  · have h0 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
        quadTensor 1 (localAction (singleLocalOp 0 M) φ) = M.det • quadTensor 1 φ := by
      refine PiLp.ext fun ⟨j, j'⟩ ↦ ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, quadTensor_one_apply,
        Matrix.det_fin_two]
      simp_rw [mul_assoc, sum_two_epsilon, localAction_singleLocalOp_zero, Fin.sum_univ_two]; ring
    have h1 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
        quadTensor 1 (localAction (singleLocalOp 1 M) φ) = localAction₂ M M (quadTensor 1 φ) := by
      refine PiLp.ext fun ⟨j, j'⟩ ↦ ?_
      simp only [quadTensor_one_apply, localAction₂_apply, Fintype.sum_prod_type]
      simp_rw [mul_assoc, sum_two_epsilon, localAction_singleLocalOp_one, Fin.sum_univ_two]; ring
    have h2 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
        quadTensor 1 (localAction (singleLocalOp 2 M) φ) = M.det • quadTensor 1 φ := by
      refine PiLp.ext fun ⟨j, j'⟩ ↦ ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, quadTensor_one_apply,
        Matrix.det_fin_two]
      simp_rw [mul_assoc, sum_two_epsilon, localAction_singleLocalOp_two, Fin.sum_univ_two]; ring
    rw [hA, h0, h1, h2, localAction₂_smul, smul_smul, otherPair_one]
  · have h0 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
        quadTensor 2 (localAction (singleLocalOp 0 M) φ) = M.det • quadTensor 2 φ := by
      refine PiLp.ext fun ⟨k, k'⟩ ↦ ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, quadTensor_two_apply,
        Matrix.det_fin_two]
      simp_rw [mul_assoc, sum_two_epsilon, localAction_singleLocalOp_zero, Fin.sum_univ_two]; ring
    have h1 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
        quadTensor 2 (localAction (singleLocalOp 1 M) φ) = M.det • quadTensor 2 φ := by
      refine PiLp.ext fun ⟨k, k'⟩ ↦ ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, quadTensor_two_apply,
        Matrix.det_fin_two]
      simp_rw [mul_assoc, sum_two_epsilon, localAction_singleLocalOp_one, Fin.sum_univ_two]; ring
    have h2 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
        quadTensor 2 (localAction (singleLocalOp 2 M) φ) = localAction₂ M M (quadTensor 2 φ) := by
      refine PiLp.ext fun ⟨k, k'⟩ ↦ ?_
      simp only [quadTensor_two_apply, localAction₂_apply, Fintype.sum_prod_type]
      simp_rw [mul_assoc, sum_two_epsilon, localAction_singleLocalOp_two, Fin.sum_univ_two]; ring
    rw [hA, h0, h1, h2, smul_smul, otherPair_two]

private lemma quadTensor_swap (x y a : Fin 3) (ψ : ThreeQubitVec) :
    quadTensor (Equiv.swap x y a) (permAction (Equiv.swap x y) ψ) = quadTensor a ψ := by
  by_cases hxy : x = y
  · subst hxy
    rw [Equiv.swap_self]
    change quadTensor a (permAction 1 ψ) = quadTensor a ψ
    rw [permAction_id]
  refine PiLp.ext fun ⟨i, j⟩ ↦ ?_
  rcases fin3_cases x with rfl | rfl | rfl <;>
    rcases fin3_cases y with rfl | rfl | rfl <;>
    rcases fin3_cases a with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | (simp only [swap_01_zero, swap_01_one, swap_01_two, swap_02_zero, swap_02_one, swap_02_two,
        swap_12_zero, swap_12_one, swap_12_two, quadTensor_zero_compact, quadTensor_one_compact,
        quadTensor_two_compact, permAction_apply, Equiv.swap_comm (1 : Fin 3) 0,
        Equiv.swap_comm (2 : Fin 3) 0, Equiv.swap_comm (2 : Fin 3) 1,
        idx₃_comp_swap_zero_one, idx₃_comp_swap_zero_two, idx₃_comp_swap_one_two]; done)
    | (simp only [swap_01_two, swap_02_zero, swap_02_one, swap_02_two, swap_12_zero,
        quadTensor_zero_compact, quadTensor_one_compact,
        quadTensor_two_compact, permAction_apply, Equiv.swap_comm (1 : Fin 3) 0,
        Equiv.swap_comm (2 : Fin 3) 0, Equiv.swap_comm (2 : Fin 3) 1,
        idx₃_comp_swap_zero_one, idx₃_comp_swap_zero_two, idx₃_comp_swap_one_two]; ring)

/-- Permutation covariance $\gamma_{\pi(a)}(\pi \cdot \psi) = \gamma_a(\psi)$ of the quadratic
tensors. -/
theorem quadTensor_permAction (π : Equiv.Perm (Fin 3)) (a : Fin 3) (ψ : ThreeQubitVec) :
    quadTensor (π a) (permAction π ψ) = quadTensor a ψ := by
  induction π using Equiv.Perm.swap_induction_on generalizing a ψ with
  | one => simp
  | swap_mul π x y _ ih =>
    rw [Equiv.Perm.mul_apply, permAction_mul, quadTensor_swap, ih]

/-- Inverse-indexed permutation covariance
$\gamma_a(\pi \cdot \psi) = \gamma_{\pi^{-1}(a)}(\psi)$. -/
theorem quadTensor_permAction_apply (π : Equiv.Perm (Fin 3)) (a : Fin 3) (ψ : ThreeQubitVec) :
    quadTensor a (permAction π ψ) = quadTensor (π⁻¹ a) ψ := by
  simpa using quadTensor_permAction π (π⁻¹ a) ψ

/-- Homogeneity of degree $2$ of the quadratic tensors: $\gamma_a(c\psi) = c^2 \gamma_a(\psi)$. -/
theorem quadTensor_smul (a : Fin 3) (c : ℂ) (ψ : ThreeQubitVec) :
    quadTensor a (c • ψ) = c ^ 2 • quadTensor a ψ := by
  refine PiLp.ext fun ⟨i, j⟩ ↦ ?_
  rcases fin3_cases a with rfl | rfl | rfl <;>
    simp only [quadTensor_zero_compact, quadTensor_one_compact, quadTensor_two_compact,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] <;>
    ring

/-- Nonnegativity of bipartite concurrence $c_{a|bc}(\psi) \ge 0$. -/
theorem concurrence_nonneg (a : Fin 3) (ψ : ThreeQubitVec) : 0 ≤ concurrence a ψ := by
  rw [concurrence_def]
  exact Real.sqrt_nonneg _

private lemma concurrence_swap (x y a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence (Equiv.swap x y a) (permAction (Equiv.swap x y) ψ) = concurrence a ψ := by
  by_cases hxy : x = y
  · subst hxy
    rw [Equiv.swap_self]
    change concurrence a (permAction 1 ψ) = concurrence a ψ
    rw [permAction_id]
  rw [concurrence_def, concurrence_def]
  simp_rw [quadTensor_permAction_apply, Equiv.swap_inv]
  rcases fin3_cases x with rfl | rfl | rfl <;>
    rcases fin3_cases y with rfl | rfl | rfl <;>
    rcases fin3_cases a with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | simp [swap_01_two, swap_02_one, swap_12_zero, Equiv.swap_comm (1 : Fin 3) 0,
        Equiv.swap_comm (2 : Fin 3) 0, Equiv.swap_comm (2 : Fin 3) 1,
        otherPair_zero, otherPair_one, otherPair_two, add_comm]

/-- Permutation covariance $c_{\pi(a)|\dots}(\pi \cdot \psi) = c_{a|bc}(\psi)$. -/
theorem concurrence_permAction (π : Equiv.Perm (Fin 3)) (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence (π a) (permAction π ψ) = concurrence a ψ := by
  induction π using Equiv.Perm.swap_induction_on generalizing a ψ with
  | one => simp
  | swap_mul π x y _ ih =>
    rw [Equiv.Perm.mul_apply, permAction_mul, concurrence_swap, ih]

/-- Inverse-indexed permutation covariance $c_{a|bc}(\pi \cdot \psi) =
c_{\pi^{-1}(a)|\dots}(\psi)$. -/
theorem concurrence_permAction_apply (π : Equiv.Perm (Fin 3)) (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence a (permAction π ψ) = concurrence (π⁻¹ a) ψ := by
  simpa using concurrence_permAction π (π⁻¹ a) ψ

/-- Local unitary invariance of bipartite concurrence $c_{a|bc}$. -/
theorem concurrence_lu_invariant (a : Fin 3) {ψ φ : ThreeQubitVec} (h : LUEquiv ψ φ) :
    concurrence a ψ = concurrence a φ := by
  obtain ⟨U, rfl⟩ := (lUEquiv_iff ψ φ).mp h
  have hnorm (b : Fin 3) :
      ‖quadTensor b (localAction (fun x ↦ (U x : Matrix (Fin 2) (Fin 2) ℂ)) φ)‖ =
        ‖quadTensor b φ‖ := by
    rw [quadTensor_localAction, norm_smul, norm_mul, norm_det_of_mem_unitaryGroup,
      norm_det_of_mem_unitaryGroup, one_mul, one_mul, localAction₂_unitary_norm]
  rw [concurrence_def, concurrence_def, hnorm, hnorm]

/-- Homogeneity of degree $2$ of bipartite concurrence:
$c_{a|bc}(c\psi) = |c|^2 c_{a|bc}(\psi)$. -/
theorem concurrence_smul (a : Fin 3) (c : ℂ) (ψ : ThreeQubitVec) :
    concurrence a (c • ψ) = ‖c‖ ^ 2 * concurrence a ψ := by
  rw [concurrence_def, concurrence_def, quadTensor_smul, quadTensor_smul, norm_smul, norm_smul,
    norm_pow, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

/-- Positive real homogeneity of degree $2$: $c_{a|bc}(r\psi) = r^2 c_{a|bc}(\psi)$ for
$r \ge 0$. -/
theorem concurrence_real_smul (a : Fin 3) {r : ℝ} (hr : 0 ≤ r) (ψ : ThreeQubitVec) :
    concurrence a (r • ψ) = r ^ 2 * concurrence a ψ := by
  rw [← Complex.coe_smul, concurrence_smul, Complex.norm_real, Real.norm_of_nonneg hr]

/-- Vanishing of $c_{a|bc}(\psi)$ is equivalent to vanishing of both complementary quadratic
tensors $\gamma_b(\psi)$ and $\gamma_c(\psi)$. -/
theorem concurrence_eq_zero_iff (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence a ψ = 0 ↔
      quadTensor (otherPair a).1 ψ = 0 ∧ quadTensor (otherPair a).2 ψ = 0 := by
  rw [concurrence_def, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero]

/-- Vanishing of bipartite concurrence $c_{a|bc}$ is an $\mathrm{LGL}$ (SLOCC) invariant. -/
theorem concurrence_lgl_eq_zero_iff (a : Fin 3) {ψ φ : ThreeQubitVec} (h : LGLEquiv ψ φ) :
    concurrence a ψ = 0 ↔ concurrence a φ = 0 := by
  obtain ⟨G, rfl⟩ := (lGLEquiv_iff ψ φ).mp h
  have hqt (x : Fin 3) :
      quadTensor x (localAction (fun b ↦ (G b : Matrix (Fin 2) (Fin 2) ℂ)) φ) = 0 ↔
        quadTensor x φ = 0 := by
    rw [quadTensor_localAction]
    have hc : (G (otherPair x).1 : Matrix (Fin 2) (Fin 2) ℂ).det *
        (G (otherPair x).2 : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
      mul_ne_zero (Matrix.GeneralLinearGroup.det (G (otherPair x).1)).ne_zero
        (Matrix.GeneralLinearGroup.det (G (otherPair x).2)).ne_zero
    constructor
    · intro h0
      have hloc : localAction₂ (G x : Matrix (Fin 2) (Fin 2) ℂ)
          (G x : Matrix (Fin 2) (Fin 2) ℂ) (quadTensor x φ) = 0 :=
        (smul_eq_zero_iff_right hc).mp h0
      have hinv := congrArg
        (localAction₂ (((G x)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
          (((G x)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) hloc
      rw [← localAction₂_mul, show (((G x)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          (G x : Matrix (Fin 2) (Fin 2) ℂ) = 1 from (G x).inv_mul,
        localAction₂_one, localAction₂_def, WithLp.ofLp_zero, Matrix.mulVec_zero] at hinv
      exact hinv
    · intro h0
      rw [h0, localAction₂_def, WithLp.ofLp_zero, Matrix.mulVec_zero]
      simp
  rw [concurrence_eq_zero_iff, concurrence_eq_zero_iff, hqt, hqt]

/-- Vanishing of bipartite concurrence $c_{a|bc}$ is an $\mathrm{LSL}$ invariant. -/
theorem concurrence_lsl_eq_zero_iff (a : Fin 3) {ψ φ : ThreeQubitVec} (h : LSLEquiv ψ φ) :
    concurrence a ψ = 0 ↔ concurrence a φ = 0 :=
  concurrence_lgl_eq_zero_iff a (lSLEquiv_implies_lGLEquiv h)

/-! ### 2. Quartic Form and Three-Tangle -/

private lemma quarticForm_form0_eq_twoQubitQuadForm (ψ : ThreeQubitVec) :
    quarticForm ψ = twoQubitQuadForm (quadTensor 0 ψ) := by
  rw [quarticForm_def]
  have hm : ∀ i i' j j' k k' l l' : Fin 2,
      (∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        epsilon i i' * epsilon j j' * epsilon k k' * epsilon l l' *
          epsilon m m' * epsilon n n' * ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ i m' n') *
          ψ.ofLp (idx₃ l' j k) * ψ.ofLp (idx₃ i' j' k')) =
        epsilon i i' * epsilon l l' * (quadTensor 0 ψ).ofLp (l, i) *
          (epsilon j j' * epsilon k k' * ψ.ofLp (idx₃ l' j k) * ψ.ofLp (idx₃ i' j' k')) := by
    intro i i' j j' k k' l l'
    rw [quadTensor_zero_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦
      Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
    ring
  have h1 :
      (∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2,
        ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
          epsilon i i' * epsilon j j' * epsilon k k' * epsilon l l' * epsilon m m' *
            epsilon n n' * ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ i m' n') *
            ψ.ofLp (idx₃ l' j k) * ψ.ofLp (idx₃ i' j' k')) =
        ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2,
          ∑ l : Fin 2, ∑ l' : Fin 2,
            epsilon i i' * epsilon l l' * (quadTensor 0 ψ).ofLp (l, i) *
              (epsilon j j' * epsilon k k' * ψ.ofLp (idx₃ l' j k) * ψ.ofLp (idx₃ i' j' k')) := by
    iterate 8 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
    exact hm _ _ _ _ _ _ _ _
  rw [h1]
  have hswap (i i' : Fin 2) :
      (∑ j : Fin 2, ∑ j' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2, ∑ l : Fin 2, ∑ l' : Fin 2,
        epsilon i i' * epsilon l l' * (quadTensor 0 ψ).ofLp (l, i) *
          (epsilon j j' * epsilon k k' * ψ.ofLp (idx₃ l' j k) * ψ.ofLp (idx₃ i' j' k'))) =
        ∑ l : Fin 2, ∑ l' : Fin 2,
          epsilon i i' * epsilon l l' * (quadTensor 0 ψ).ofLp (l, i) *
            (quadTensor 0 ψ).ofLp (l', i') := by
    refine Eq.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_swap2_2 _) ?_
    rw [sum_swap2_2]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [quadTensor_zero_apply (i := l') (i' := i')]
    simp only [Finset.mul_sum]
  have h2 :
      (∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2,
        ∑ l : Fin 2, ∑ l' : Fin 2,
          epsilon i i' * epsilon l l' * (quadTensor 0 ψ).ofLp (l, i) *
            (epsilon j j' * epsilon k k' * ψ.ofLp (idx₃ l' j k) * ψ.ofLp (idx₃ i' j' k'))) =
        ∑ i : Fin 2, ∑ i' : Fin 2, ∑ l : Fin 2, ∑ l' : Fin 2,
          epsilon i i' * epsilon l l' * (quadTensor 0 ψ).ofLp (l, i) *
            (quadTensor 0 ψ).ofLp (l', i') := by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hswap _ _
  rw [h2]
  rw [twoQubitQuadForm_eq_eps]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [quadTensor_symm 0 ψ l i, quadTensor_symm 0 ψ l' i']

/-- Polynomial identity relating the quartic form to Cayley's hyperdeterminant:
$q(\psi) = -2\,\mathrm{Det}(\psi)$. -/
theorem quarticForm_eq_neg_two_cayleyHyperdet (ψ : ThreeQubitVec) :
    quarticForm ψ = -2 * cayleyHyperdet ψ := by
  rw [quarticForm_form0_eq_twoQubitQuadForm, twoQubitQuadForm_def, Matrix.det_fin_two]
  simp only [Matrix.unflattenBipartite_apply, quadTensor_zero_compact, cayleyHyperdet_def]
  ring

/-- Representation of the quartic form $q(\psi) = 2\det(\gamma_a(\psi))$ for every
$a \in \{0, 1, 2\}$. -/
theorem quarticForm_eq_twoQubitQuadForm_quadTensor (a : Fin 3) (ψ : ThreeQubitVec) :
    quarticForm ψ = twoQubitQuadForm (quadTensor a ψ) := by
  rw [quarticForm_eq_neg_two_cayleyHyperdet]
  rcases fin3_cases a with rfl | rfl | rfl
  · rw [twoQubitQuadForm_def, Matrix.det_fin_two]
    simp only [Matrix.unflattenBipartite_apply, quadTensor_zero_compact, cayleyHyperdet_def]
    ring
  · rw [twoQubitQuadForm_def, Matrix.det_fin_two]
    simp only [Matrix.unflattenBipartite_apply, quadTensor_one_compact, cayleyHyperdet_def]
    ring
  · rw [twoQubitQuadForm_def, Matrix.det_fin_two]
    simp only [Matrix.unflattenBipartite_apply, quadTensor_two_compact, cayleyHyperdet_def]
    ring

/-- Second $\epsilon$-contraction form of `quarticForm` (splitting qubit $1$). -/
theorem quarticForm_eq_form2 (ψ : ThreeQubitVec) :
    quarticForm ψ =
      ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
        ∑ k : Fin 2, ∑ k' : Fin 2, ∑ l : Fin 2, ∑ l' : Fin 2,
          ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
            epsilon i i' * epsilon j j' * epsilon k k' *
            epsilon l l' * epsilon m m' * epsilon n n' *
            ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ l' j n') *
            ψ.ofLp (idx₃ i m' k) * ψ.ofLp (idx₃ i' j' k') := by
  rw [quarticForm_eq_twoQubitQuadForm_quadTensor 1 ψ, twoQubitQuadForm_eq_eps]
  symm
  have hinner1 (i i' j j' k k' : Fin 2) :
      (∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        epsilon i i' * epsilon j j' * epsilon k k' * epsilon l l' * epsilon m m' * epsilon n n' *
          ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ l' j n') *
          ψ.ofLp (idx₃ i m' k) * ψ.ofLp (idx₃ i' j' k')) =
        ∑ m : Fin 2, ∑ m' : Fin 2,
          epsilon m m' * (quadTensor 1 ψ).ofLp (m, j) *
            (epsilon i i' * epsilon j j' * epsilon k k' *
              ψ.ofLp (idx₃ i m' k) * ψ.ofLp (idx₃ i' j' k')) := by
    rw [sum_swap2_2]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [quadTensor_one_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    iterate 4 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
    ring
  have houter :
      (∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2,
        ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
          epsilon i i' * epsilon j j' * epsilon k k' * epsilon l l' * epsilon m m' *
            epsilon n n' * ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ l' j n') *
            ψ.ofLp (idx₃ i m' k) * ψ.ofLp (idx₃ i' j' k')) =
        ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2,
          ∑ m : Fin 2, ∑ m' : Fin 2,
            epsilon m m' * (quadTensor 1 ψ).ofLp (m, j) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i m' k) * ψ.ofLp (idx₃ i' j' k')) := by
    iterate 6 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
    exact hinner1 _ _ _ _ _ _
  rw [houter]
  calc (∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2,
        ∑ m : Fin 2, ∑ m' : Fin 2,
          epsilon m m' * (quadTensor 1 ψ).ofLp (m, j) *
            (epsilon i i' * epsilon j j' * epsilon k k' *
              ψ.ofLp (idx₃ i m' k) * ψ.ofLp (idx₃ i' j' k')))
      = ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2,
          ∑ k : Fin 2, ∑ k' : Fin 2,
            epsilon m m' * (quadTensor 1 ψ).ofLp (m, j) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i m' k) * ψ.ofLp (idx₃ i' j' k')) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_swap2_2 _
    _ = ∑ i : Fin 2, ∑ i' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
          ∑ k : Fin 2, ∑ k' : Fin 2,
            epsilon m m' * (quadTensor 1 ψ).ofLp (m, j) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i m' k) * ψ.ofLp (idx₃ i' j' k')) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_swap2_2 _
    _ = ∑ m : Fin 2, ∑ m' : Fin 2, ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
          ∑ k : Fin 2, ∑ k' : Fin 2,
            epsilon m m' * (quadTensor 1 ψ).ofLp (m, j) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i m' k) * ψ.ofLp (idx₃ i' j' k')) := by
          rw [sum_swap2_2]
    _ = ∑ m : Fin 2, ∑ m' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ i : Fin 2, ∑ i' : Fin 2,
          ∑ k : Fin 2, ∑ k' : Fin 2,
            epsilon m m' * (quadTensor 1 ψ).ofLp (m, j) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i m' k) * ψ.ofLp (idx₃ i' j' k')) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_swap2_2 _
    _ = ∑ m : Fin 2, ∑ m' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
          epsilon m m' * epsilon j j' * (quadTensor 1 ψ).ofLp (m, j) *
            (quadTensor 1 ψ).ofLp (m', j') := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [quadTensor_one_apply (j := m') (j' := j')]
          simp only [Finset.mul_sum]
          iterate 4 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
          ring

/-- Third $\epsilon$-contraction form of `quarticForm` (splitting qubit $2$). -/
theorem quarticForm_eq_form3 (ψ : ThreeQubitVec) :
    quarticForm ψ =
      ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
        ∑ k : Fin 2, ∑ k' : Fin 2, ∑ l : Fin 2, ∑ l' : Fin 2,
          ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
            epsilon i i' * epsilon j j' * epsilon k k' *
            epsilon l l' * epsilon m m' * epsilon n n' *
            ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ l' m' k) *
            ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k') := by
  rw [quarticForm_eq_twoQubitQuadForm_quadTensor 2 ψ, twoQubitQuadForm_eq_eps]
  symm
  have hinner1 (i i' j j' k k' : Fin 2) :
      (∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        epsilon i i' * epsilon j j' * epsilon k k' * epsilon l l' * epsilon m m' * epsilon n n' *
          ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ l' m' k) *
          ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k')) =
        ∑ n : Fin 2, ∑ n' : Fin 2,
          epsilon n n' * (quadTensor 2 ψ).ofLp (n, k) *
            (epsilon i i' * epsilon j j' * epsilon k k' *
              ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k')) := by
    calc (∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
          epsilon i i' * epsilon j j' * epsilon k k' * epsilon l l' * epsilon m m' * epsilon n n' *
            ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ l' m' k) *
            ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k'))
        = ∑ l : Fin 2, ∑ l' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2,
            epsilon i i' * epsilon j j' * epsilon k k' * epsilon l l' * epsilon m m' *
              epsilon n n' * ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ l' m' k) *
              ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k') := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_swap2_2 _
      _ = ∑ n : Fin 2, ∑ n' : Fin 2, ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2,
            epsilon i i' * epsilon j j' * epsilon k k' * epsilon l l' * epsilon m m' *
              epsilon n n' * ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ l' m' k) *
              ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k') := by
            rw [sum_swap2_2]
      _ = ∑ n : Fin 2, ∑ n' : Fin 2,
            epsilon n n' * (quadTensor 2 ψ).ofLp (n, k) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k')) := by
            refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
            rw [quadTensor_two_apply]
            simp only [Finset.mul_sum, Finset.sum_mul]
            iterate 4 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
            ring
  have houter :
      (∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2,
        ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
          epsilon i i' * epsilon j j' * epsilon k k' * epsilon l l' * epsilon m m' *
            epsilon n n' * ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ l' m' k) *
            ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k')) =
        ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2,
          ∑ n : Fin 2, ∑ n' : Fin 2,
            epsilon n n' * (quadTensor 2 ψ).ofLp (n, k) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k')) := by
    iterate 6 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
    exact hinner1 _ _ _ _ _ _
  rw [houter]
  calc (∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2,
        ∑ n : Fin 2, ∑ n' : Fin 2,
          epsilon n n' * (quadTensor 2 ψ).ofLp (n, k) *
            (epsilon i i' * epsilon j j' * epsilon k k' *
              ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k')))
      = ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
          ∑ k : Fin 2, ∑ k' : Fin 2,
            epsilon n n' * (quadTensor 2 ψ).ofLp (n, k) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k')) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_swap2_2 _
    _ = ∑ i : Fin 2, ∑ i' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
          ∑ k : Fin 2, ∑ k' : Fin 2,
            epsilon n n' * (quadTensor 2 ψ).ofLp (n, k) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k')) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_swap2_2 _
    _ = ∑ n : Fin 2, ∑ n' : Fin 2, ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
          ∑ k : Fin 2, ∑ k' : Fin 2,
            epsilon n n' * (quadTensor 2 ψ).ofLp (n, k) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k')) := by
          rw [sum_swap2_2]
    _ = ∑ n : Fin 2, ∑ n' : Fin 2, ∑ i : Fin 2, ∑ i' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2,
          ∑ j : Fin 2, ∑ j' : Fin 2,
            epsilon n n' * (quadTensor 2 ψ).ofLp (n, k) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k')) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_swap2_2 _
    _ = ∑ n : Fin 2, ∑ n' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2, ∑ i : Fin 2, ∑ i' : Fin 2,
          ∑ j : Fin 2, ∑ j' : Fin 2,
            epsilon n n' * (quadTensor 2 ψ).ofLp (n, k) *
              (epsilon i i' * epsilon j j' * epsilon k k' *
                ψ.ofLp (idx₃ i j n') * ψ.ofLp (idx₃ i' j' k')) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_swap2_2 _
    _ = ∑ n : Fin 2, ∑ n' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2,
          epsilon n n' * epsilon k k' * (quadTensor 2 ψ).ofLp (n, k) *
            (quadTensor 2 ψ).ofLp (n', k') := by
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [quadTensor_two_apply (k := n') (k' := k')]
          simp only [Finset.mul_sum]
          iterate 4 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
          ring

/-- Local transformation law for the quartic form:
$q((A_0 \otimes A_1 \otimes A_2)|\psi\rangle) = \det(A_0)^2\det(A_1)^2\det(A_2)^2 q(\psi)$. -/
theorem quarticForm_localAction (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    quarticForm (localAction A ψ) =
      (A 0).det ^ 2 * (A 1).det ^ 2 * (A 2).det ^ 2 * quarticForm ψ := by
  rw [quarticForm_eq_twoQubitQuadForm_quadTensor 0, quadTensor_localAction, otherPair_zero,
    twoQubitQuadForm_smul, twoQubitQuadForm_localAction₂,
    ← quarticForm_eq_twoQubitQuadForm_quadTensor 0]
  ring

/-- Permutation invariance of the quartic form $q(\pi \cdot \psi) = q(\psi)$. -/
theorem quarticForm_permAction (π : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) :
    quarticForm (permAction π ψ) = quarticForm ψ := by
  rw [quarticForm_eq_twoQubitQuadForm_quadTensor (π 0), quadTensor_permAction,
    ← quarticForm_eq_twoQubitQuadForm_quadTensor 0]

/-- Homogeneity of degree $4$ of the quartic form: $q(c\psi) = c^4 q(\psi)$. -/
theorem quarticForm_smul (c : ℂ) (ψ : ThreeQubitVec) :
    quarticForm (c • ψ) = c ^ 4 * quarticForm ψ := by
  rw [quarticForm_eq_twoQubitQuadForm_quadTensor 0, quadTensor_smul, twoQubitQuadForm_smul,
    ← quarticForm_eq_twoQubitQuadForm_quadTensor 0]
  ring

/-- Nonnegativity of the three-tangle $\tau(\psi) \ge 0$. -/
theorem threeTangle_nonneg (ψ : ThreeQubitVec) : 0 ≤ threeTangle ψ := by
  rw [threeTangle_def]
  positivity

/-- Hyperdeterminant formula $\tau(\psi) = 4|\mathrm{Det}(\psi)|$. -/
theorem threeTangle_eq_four_norm_hyperdet (ψ : ThreeQubitVec) :
    threeTangle ψ = 4 * ‖cayleyHyperdet ψ‖ := by
  rw [threeTangle_def, quarticForm_eq_neg_two_cayleyHyperdet, norm_mul, norm_neg,
    Complex.norm_ofNat]
  ring

/-- Local transformation law for the three-tangle under $A_0 \otimes A_1 \otimes A_2$. -/
theorem threeTangle_localAction (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    threeTangle (localAction A ψ) =
      ‖(A 0).det‖ ^ 2 * ‖(A 1).det‖ ^ 2 * ‖(A 2).det‖ ^ 2 * threeTangle ψ := by
  rw [threeTangle_def, quarticForm_localAction]
  simp only [norm_mul, norm_pow]
  rw [threeTangle_def]
  ring

/-- Local unitary invariance of the three-tangle $\tau$. -/
theorem threeTangle_lu_invariant {ψ φ : ThreeQubitVec} (h : LUEquiv ψ φ) :
    threeTangle ψ = threeTangle φ := by
  obtain ⟨U, rfl⟩ := (lUEquiv_iff ψ φ).mp h
  rw [threeTangle_localAction]
  simp [norm_det_of_mem_unitaryGroup]

/-- Local special linear invariance of the three-tangle $\tau$. -/
theorem threeTangle_lsl_invariant {ψ φ : ThreeQubitVec} (h : LSLEquiv ψ φ) :
    threeTangle ψ = threeTangle φ := by
  obtain ⟨A, rfl⟩ := (lSLEquiv_iff ψ φ).mp h
  rw [threeTangle_localAction]
  simp

/-- Permutation invariance of the three-tangle $\tau(\pi \cdot \psi) = \tau(\psi)$. -/
theorem threeTangle_permAction (π : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) :
    threeTangle (permAction π ψ) = threeTangle ψ := by
  rw [threeTangle_def, quarticForm_permAction, threeTangle_def]

/-- Homogeneity of degree $4$ of the three-tangle: $\tau(c\psi) = |c|^4 \tau(\psi)$. -/
theorem threeTangle_smul (c : ℂ) (ψ : ThreeQubitVec) :
    threeTangle (c • ψ) = ‖c‖ ^ 4 * threeTangle ψ := by
  rw [threeTangle_def, quarticForm_smul, norm_mul, norm_pow, threeTangle_def]
  ring

/-- Positive real homogeneity of degree $4$: $\tau(r\psi) = r^4 \tau(\psi)$ for $r \ge 0$. -/
theorem threeTangle_real_smul {r : ℝ} (hr : 0 ≤ r) (ψ : ThreeQubitVec) :
    threeTangle (r • ψ) = r ^ 4 * threeTangle ψ := by
  rw [← Complex.coe_smul, threeTangle_smul, Complex.norm_real, Real.norm_of_nonneg hr]

/-- Vanishing of the three-tangle $\tau$ is an $\mathrm{LGL}$ (SLOCC) invariant. -/
theorem threeTangle_lgl_eq_zero_iff {ψ φ : ThreeQubitVec} (h : LGLEquiv ψ φ) :
    threeTangle ψ = 0 ↔ threeTangle φ = 0 := by
  obtain ⟨G, rfl⟩ := (lGLEquiv_iff ψ φ).mp h
  rw [threeTangle_localAction]
  have hdet (a : Fin 3) : ‖(G a : Matrix (Fin 2) (Fin 2) ℂ).det‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Matrix.GeneralLinearGroup.det (G a)).ne_zero
  have hc : ‖(G 0 : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2 *
      ‖(G 1 : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2 *
      ‖(G 2 : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hdet 0)) (pow_ne_zero 2 (hdet 1)))
      (pow_ne_zero 2 (hdet 2))
  exact mul_eq_zero_iff_left hc

/-! ### 3. Cubic Tensor and W-Entanglement Measure -/

private lemma sum_three_epsilon (g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
      epsilon l l' * (epsilon m m' * (epsilon n n' * g l l' m m' n n'))) =
    (g 0 1 0 1 0 1 - g 0 1 0 1 1 0 - (g 0 1 1 0 0 1 - g 0 1 1 0 1 0)) -
      (g 1 0 0 1 0 1 - g 1 0 0 1 1 0 - (g 1 0 1 0 0 1 - g 1 0 1 0 1 0)) := by
  simp [Fin.sum_univ_two]; ring

private lemma cubicTensor_compact (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (cubicTensor ψ).ofLp (idx₃ i j k) =
      -((quadTensor 0 ψ).ofLp (i, 0) * ψ.ofLp (idx₃ 1 j k) -
        (quadTensor 0 ψ).ofLp (i, 1) * ψ.ofLp (idx₃ 0 j k)) := by
  rw [cubicTensor_apply, quadTensor_zero_compact, quadTensor_zero_compact]
  simp only [Finset.sum_neg_distrib]
  congr 1
  simp only [mul_assoc, sum_three_epsilon]
  ring

private lemma cubicTensor_compact_one (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (cubicTensor ψ).ofLp (idx₃ i j k) =
      -((quadTensor 1 ψ).ofLp (j, 0) * ψ.ofLp (idx₃ i 1 k) -
        (quadTensor 1 ψ).ofLp (j, 1) * ψ.ofLp (idx₃ i 0 k)) := by
  rw [cubicTensor_compact]
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;>
    simp only [quadTensor_zero_compact, quadTensor_one_compact] <;>
    ring

private lemma cubicTensor_compact_two (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (cubicTensor ψ).ofLp (idx₃ i j k) =
      -((quadTensor 2 ψ).ofLp (k, 0) * ψ.ofLp (idx₃ i j 1) -
        (quadTensor 2 ψ).ofLp (k, 1) * ψ.ofLp (idx₃ i j 0)) := by
  rw [cubicTensor_compact]
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;>
    simp only [quadTensor_zero_compact, quadTensor_two_compact] <;>
    ring

/-- Second $\epsilon$-contraction form of `cubicTensor`. -/
theorem cubicTensor_eq_form2 (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (cubicTensor ψ).ofLp (idx₃ i j k) =
      ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        -(epsilon l l' * epsilon m m' * epsilon n n' *
          ψ.ofLp (idx₃ l j n) * ψ.ofLp (idx₃ l' m n') * ψ.ofLp (idx₃ i m' k)) := by
  rw [cubicTensor_apply]
  simp only [Finset.sum_neg_distrib]
  congr 1
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;>
    simp only [mul_assoc, sum_three_epsilon] <;>
    ring

/-- Third $\epsilon$-contraction form of `cubicTensor`. -/
theorem cubicTensor_eq_form3 (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (cubicTensor ψ).ofLp (idx₃ i j k) =
      ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        -(epsilon l l' * epsilon m m' * epsilon n n' *
          ψ.ofLp (idx₃ l m k) * ψ.ofLp (idx₃ l' m' n) * ψ.ofLp (idx₃ i j n')) := by
  rw [cubicTensor_apply]
  simp only [Finset.sum_neg_distrib]
  congr 1
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;>
    simp only [mul_assoc, sum_three_epsilon] <;>
    ring

/-- Local transformation law for the cubic tensor:
$|T((A_0 \otimes A_1 \otimes A_2)|\psi\rangle)\rangle = \det(A_0)\det(A_1)\det(A_2)\,
(A_0 \otimes A_1 \otimes A_2)|T(\psi)\rangle$. -/
theorem cubicTensor_localAction (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    cubicTensor (localAction A ψ) =
      ((A 0).det * (A 1).det * (A 2).det) • localAction A (cubicTensor ψ) := by
  have hA : localAction A ψ = localAction (singleLocalOp 0 (A 0))
      (localAction (singleLocalOp 1 (A 1)) (localAction (singleLocalOp 2 (A 2)) ψ)) := by
    rw [← localAction_mul, ← localAction_mul]
    congr 1; funext x; fin_cases x <;> simp
  have h0 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
      cubicTensor (localAction (singleLocalOp 0 M) φ) =
        M.det • localAction (singleLocalOp 0 M) (cubicTensor φ) := by
    refine PiLp.ext fun σ ↦ ?_
    rw [idx₃_eta σ, cubicTensor_compact, quadTensor_localAction 0, otherPair_zero,
      singleLocalOp_ne (by decide), singleLocalOp_ne (by decide), singleLocalOp_self,
      Matrix.det_one, mul_one, one_smul]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, localAction₂_apply,
      Fintype.sum_prod_type, localAction_singleLocalOp_zero, cubicTensor_compact,
      Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  have h1 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
      cubicTensor (localAction (singleLocalOp 1 M) φ) =
        M.det • localAction (singleLocalOp 1 M) (cubicTensor φ) := by
    refine PiLp.ext fun σ ↦ ?_
    rw [idx₃_eta σ, cubicTensor_compact_one, quadTensor_localAction 1, otherPair_one,
      singleLocalOp_ne (by decide), singleLocalOp_ne (by decide), singleLocalOp_self,
      Matrix.det_one, mul_one, one_smul]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, localAction₂_apply,
      Fintype.sum_prod_type, localAction_singleLocalOp_one, cubicTensor_compact_one,
      Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  have h2 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
      cubicTensor (localAction (singleLocalOp 2 M) φ) =
        M.det • localAction (singleLocalOp 2 M) (cubicTensor φ) := by
    refine PiLp.ext fun σ ↦ ?_
    rw [idx₃_eta σ, cubicTensor_compact_two, quadTensor_localAction 2, otherPair_two,
      singleLocalOp_ne (by decide), singleLocalOp_ne (by decide), singleLocalOp_self,
      Matrix.det_one, mul_one, one_smul]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, localAction₂_apply,
      Fintype.sum_prod_type, localAction_singleLocalOp_two, cubicTensor_compact_two,
      Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  rw [hA, h0, h1, h2]
  simp only [localAction_smul, smul_smul]
  rw [← mul_assoc]
  congr 1
  rw [← localAction_mul, ← localAction_mul]
  congr 1; funext x; fin_cases x <;> simp

private lemma cubicTensor_swap (x y : Fin 3) (ψ : ThreeQubitVec) :
    cubicTensor (permAction (Equiv.swap x y) ψ) =
      permAction (Equiv.swap x y) (cubicTensor ψ) := by
  refine PiLp.ext fun σ ↦ ?_
  rw [permAction_apply, idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl
  · simp
  · rw [idx₃_comp_swap_zero_one]
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      rcases fin2_cases k with rfl | rfl <;>
      simp only [cubicTensor_compact, quadTensor_zero_compact, permAction_apply,
        idx₃_comp_swap_zero_one] <;> ring
  · rw [idx₃_comp_swap_zero_two]
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      rcases fin2_cases k with rfl | rfl <;>
      simp only [cubicTensor_compact, quadTensor_zero_compact, permAction_apply,
        idx₃_comp_swap_zero_two] <;> ring
  · rw [Equiv.swap_comm, idx₃_comp_swap_zero_one]
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      rcases fin2_cases k with rfl | rfl <;>
      simp only [cubicTensor_compact, quadTensor_zero_compact, permAction_apply,
        idx₃_comp_swap_zero_one] <;> ring
  · simp
  · have hq0 : quadTensor 0 (permAction (Equiv.swap 1 2) ψ) = quadTensor 0 ψ := by
      have h := quadTensor_swap 1 2 0 ψ
      rwa [swap_12_zero] at h
    rw [idx₃_comp_swap_one_two, cubicTensor_compact, cubicTensor_compact, hq0]
    simp [permAction_apply, idx₃_comp_swap_one_two]
  · rw [Equiv.swap_comm, idx₃_comp_swap_zero_two]
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      rcases fin2_cases k with rfl | rfl <;>
      simp only [cubicTensor_compact, quadTensor_zero_compact, permAction_apply,
        idx₃_comp_swap_zero_two] <;> ring
  · have hq0 : quadTensor 0 (permAction (Equiv.swap 1 2) ψ) = quadTensor 0 ψ := by
      have h := quadTensor_swap 1 2 0 ψ
      rwa [swap_12_zero] at h
    rw [Equiv.swap_comm, idx₃_comp_swap_one_two, cubicTensor_compact, cubicTensor_compact, hq0]
    simp [permAction_apply, idx₃_comp_swap_one_two]
  · simp

/-- Permutation covariance $|T(\pi \cdot \psi)\rangle = \pi \cdot |T(\psi)\rangle$. -/
theorem cubicTensor_permAction (π : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) :
    cubicTensor (permAction π ψ) = permAction π (cubicTensor ψ) := by
  induction π using Equiv.Perm.swap_induction_on generalizing ψ with
  | one => simp
  | swap_mul π x y _ ih =>
    rw [permAction_mul, permAction_mul, cubicTensor_swap, ih]

/-- Homogeneity of degree $3$ of the cubic tensor: $|T(c\psi)\rangle = c^3 |T(\psi)\rangle$. -/
theorem cubicTensor_smul (c : ℂ) (ψ : ThreeQubitVec) :
    cubicTensor (c • ψ) = c ^ 3 • cubicTensor ψ := by
  refine PiLp.ext fun σ ↦ ?_
  rw [idx₃_eta σ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, cubicTensor_compact,
    cubicTensor_compact, quadTensor_smul]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Nonnegativity of the $W$-entanglement measure $\omega(\psi) \ge 0$. -/
theorem wMeasure_nonneg (ψ : ThreeQubitVec) : 0 ≤ wMeasure ψ := by
  rw [wMeasure_def]
  positivity

/-- Local unitary invariance of the $W$-entanglement measure $\omega$. -/
theorem wMeasure_lu_invariant {ψ φ : ThreeQubitVec} (h : LUEquiv ψ φ) :
    wMeasure ψ = wMeasure φ := by
  obtain ⟨U, rfl⟩ := (lUEquiv_iff ψ φ).mp h
  rw [wMeasure_def, wMeasure_def, cubicTensor_localAction, norm_smul, norm_mul, norm_mul,
    norm_det_of_mem_unitaryGroup, norm_det_of_mem_unitaryGroup, norm_det_of_mem_unitaryGroup,
    one_mul, one_mul, one_mul, localAction_unitary_norm]

/-- Permutation invariance of the $W$-entanglement measure
$\omega(\pi \cdot \psi) = \omega(\psi)$. -/
theorem wMeasure_permAction (π : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) :
    wMeasure (permAction π ψ) = wMeasure ψ := by
  rw [wMeasure_def, wMeasure_def, cubicTensor_permAction, norm_permAction]

/-- Homogeneity of degree $3$ of the $W$-measure: $\omega(c\psi) = |c|^3 \omega(\psi)$. -/
theorem wMeasure_smul (c : ℂ) (ψ : ThreeQubitVec) :
    wMeasure (c • ψ) = ‖c‖ ^ 3 * wMeasure ψ := by
  rw [wMeasure_def, wMeasure_def, cubicTensor_smul, norm_smul, norm_pow]
  ring

/-- Positive real homogeneity of degree $3$: $\omega(r\psi) = r^3 \omega(\psi)$ for $r \ge 0$. -/
theorem wMeasure_real_smul {r : ℝ} (hr : 0 ≤ r) (ψ : ThreeQubitVec) :
    wMeasure (r • ψ) = r ^ 3 * wMeasure ψ := by
  rw [← Complex.coe_smul, wMeasure_smul, Complex.norm_real, Real.norm_of_nonneg hr]

/-- Vanishing of the $W$-measure $\omega$ is an $\mathrm{LGL}$ (SLOCC) invariant. -/
theorem wMeasure_lgl_eq_zero_iff {ψ φ : ThreeQubitVec} (h : LGLEquiv ψ φ) :
    wMeasure ψ = 0 ↔ wMeasure φ = 0 := by
  obtain ⟨G, rfl⟩ := (lGLEquiv_iff ψ φ).mp h
  have hzero (χ : ThreeQubitVec) : wMeasure χ = 0 ↔ cubicTensor χ = 0 := by
    rw [wMeasure_def, mul_eq_zero]
    simp
  rw [hzero, hzero, cubicTensor_localAction]
  have hc : (G 0 : Matrix (Fin 2) (Fin 2) ℂ).det *
      (G 1 : Matrix (Fin 2) (Fin 2) ℂ).det *
      (G 2 : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det (G 0)).ne_zero
      (Matrix.GeneralLinearGroup.det (G 1)).ne_zero)
      (Matrix.GeneralLinearGroup.det (G 2)).ne_zero
  constructor
  · intro h0
    have hloc : localAction (fun a ↦ (G a : Matrix (Fin 2) (Fin 2) ℂ)) (cubicTensor φ) = 0 :=
      (smul_eq_zero_iff_right hc).mp h0
    have hinv := congrArg
      (localAction (fun a ↦ (((G a)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))) hloc
    rw [← localAction_mul, show (fun a : Fin 3 ↦
        (((G a)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          (G a : Matrix (Fin 2) (Fin 2) ℂ)) = fun _ ↦ 1 from funext fun a ↦ (G a).inv_mul,
      localAction_one, localAction_def, WithLp.ofLp_zero, Matrix.mulVec_zero] at hinv
    exact hinv
  · intro h0
    rw [h0, localAction_def, WithLp.ofLp_zero, Matrix.mulVec_zero]
    simp

/-- Vanishing of the $W$-measure $\omega$ is an $\mathrm{LSL}$ invariant. -/
theorem wMeasure_lsl_eq_zero_iff {ψ φ : ThreeQubitVec} (h : LSLEquiv ψ φ) :
    wMeasure ψ = 0 ↔ wMeasure φ = 0 :=
  wMeasure_lgl_eq_zero_iff (lSLEquiv_implies_lGLEquiv h)

end Papers.arxiv_2511_07617

end

end
