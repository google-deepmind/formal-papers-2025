module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hong Wang, Hongfei Fu,
   "High-order nonuniform time-stepping and MBP-preserving linear schemes for the time-fractional
   Allen-Cahn equation", arXiv:2508.19965, https://arxiv.org/abs/2508.19965. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_19965.L21Predictor

/-!
# Balanced Nonuniform $L2$-$1_\sigma$-sESAV Scheme: Solvability, Energy Stability, and MBP

Formalizes Sections 4.1–4.2 of Zhang, Wang, and Fu (`arXiv:2508.19965`) on the two-dimensional
periodic finite-difference grid `ZMod M × ZMod M → ℝ` (`[NeZero M]`) under standard Lean axioms,
building on the kernel properties and first-step predictor convergence in `L21Predictor.lean`
(the unbalanced scheme of Section 4.3 is formalized in `UnbalancedL21Scheme.lean`):

1. **Uniform reformulation, SPD, diagonal dominance & unique solvability** (Remark 6):
   `l21Step1_iff_l21UniformForm`, `l21StepN_iff_l21UniformForm`, `l21UniformForm_matrix_posDef`,
   `l21UniformForm_matrix_strictDiagDom`, `l21UniformForm_matrix_isUnit`,
   `l21Step_general_existsUnique`, `existsUnique_l21UniformForm_step`,
   `l21SESAV_general_traj_existsUnique`, `existsUnique_l21SESAV_step`,
   `existsUnique_l21SESAVScheme`.
2. **Balanced energy stability & MBP** (Theorems 4.4–4.5): `l21Step_energy_le_of_pde_sav`,
   `l21Step_energy_decrease_of_step_le`, `thm_energy_L21`, `l21_mbp_step_general`, `thm_MBP_L21`,
   `step_le_implies_inner_and_cov`, `thm_MBP_L21_of_predIter`, `thm_MBP_L21_of_isPotentialMonotone`.

## Main declarations

- `Papers.arxiv_2508_19965.l21Step1_iff_l21UniformForm`,
  `Papers.arxiv_2508_19965.l21StepN_iff_l21UniformForm`,
  `Papers.arxiv_2508_19965.l21UniformForm_matrix_posDef`,
  `Papers.arxiv_2508_19965.l21UniformForm_matrix_strictDiagDom`,
  `Papers.arxiv_2508_19965.l21UniformForm_matrix_isUnit`,
  `Papers.arxiv_2508_19965.l21Step_general_existsUnique`,
  `Papers.arxiv_2508_19965.existsUnique_l21UniformForm_step`,
  `Papers.arxiv_2508_19965.l21SESAV_general_traj_existsUnique`,
  `Papers.arxiv_2508_19965.existsUnique_l21SESAV_step`,
  `Papers.arxiv_2508_19965.existsUnique_l21SESAVScheme`.
- `Papers.arxiv_2508_19965.l21Step_energy_le_of_pde_sav`,
  `Papers.arxiv_2508_19965.l21Step_energy_decrease_of_step_le`,
  `Papers.arxiv_2508_19965.thm_energy_L21`,
  `Papers.arxiv_2508_19965.l21_mbp_step_general`,
  `Papers.arxiv_2508_19965.thm_MBP_L21`,
  `Papers.arxiv_2508_19965.step_le_implies_inner_and_cov`,
  `Papers.arxiv_2508_19965.thm_MBP_L21_of_predIter`,
  `Papers.arxiv_2508_19965.thm_MBP_L21_of_isPotentialMonotone`.

## Source correspondence

- `tFAC_sESAV_MBP.tex` (`arXiv:2508.19965`):
  - Section 4.1 Remark 6 (Eqs. (4.11)–(4.12), L1491–1505):
    `l21Step1_iff_l21UniformForm`, `l21StepN_iff_l21UniformForm`, `l21UniformForm_matrix_posDef`,
    `l21UniformForm_matrix_strictDiagDom`, `l21UniformForm_matrix_isUnit`,
    `existsUnique_l21UniformForm_step`, `existsUnique_l21SESAV_step`,
    `existsUnique_l21SESAVScheme`.
  - Section 4.2 Theorem 4.4 (Eqs. (4.13)–(4.16), L1512–1557): `thm_energy_L21`.
  - Section 4.2 Theorem 4.5 (Eqs. (4.17)–(4.23), L1559–1671): `thm_MBP_L21`,
    `thm_MBP_L21_of_predIter`, `thm_MBP_L21_of_isPotentialMonotone`.

## Formalization Notes

- Remark 6 (Eq. (4.11)): moving the history sum from the left-hand side of
  Eq. (4.6) to the right-hand side carries a minus sign `- ∑_{k=1}^{n-1} ...` rather
  than `+ ∑_{k=1}^{n-1} ...`, matching `IsL21UniformForm`.
-/

public section

namespace Papers.arxiv_2508_19965

open Filter Matrix NumericalAnalysis Real Set
open scoped BigOperators NNReal Topology

/-! ### 1. Uniform Reformulation, SPD, Diagonal Dominance, and Unique Solvability (Remark 6) -/

section UniformFormAndSolvability

private lemma periodicInner_div_right (M : ℕ) [NeZero M] (h τ : ℝ) (u v : ZMod M × ZMod M → ℝ) :
    periodicInner M h u (fun p ↦ v p / τ) = periodicInner M h u v / τ := by
  simp only [periodicInner_def, dotProduct, ← mul_div_assoc, ← Finset.sum_div]

/-- Equivalence between `IsL21Step1` and `IsL21UniformForm` at `n = 1`. -/
theorem l21Step1_iff_l21UniformForm (M : ℕ) [NeZero M] (α h m ε κ : ℝ) {t : ℕ → ℝ}
    (ht : StrictMono t) (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) :
    IsL21Step1 M α h m ε κ t F f V φ φhat R ↔
      IsL21UniformForm M α h m ε κ t F f V φ φhat R 1 := by
  have hτ : gridStep t 1 ≠ 0 := (gridStep_pos ht le_rfl).ne'
  rw [isL21Step1_iff, isL21UniformForm_iff]
  simp only [Nat.sub_self, show Finset.Icc 1 0 = ∅ by simp, Finset.sum_empty]
  refine and_congr ⟨fun hpde ↦ ?_, fun hpde p ↦ ?_⟩ ?_
  · ext p; have hp := hpde p; rw [l21Caputo_one, l21WeightGrid_eq_smul] at hp
    simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢; linarith
  · have hp := congrFun hpde p; rw [l21Caputo_one, l21WeightGrid_eq_smul]
    simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢; linarith
  · rw [show (fun p ↦ (φ 1 p - φ 0 p) / gridStep t 1) =
        (fun p ↦ (φ 1 - φ 0) p / gridStep t 1) from rfl,
      periodicInner_div_right, ← mul_div_assoc, div_left_inj₀ hτ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence between `IsL21StepN` and the cut-off extrapolation equation paired with
`IsL21UniformForm` for `n ≥ 2` (with the corrected `- ∑` sign on the history term). -/
theorem l21StepN_iff_l21UniformForm (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) {t : ℕ → ℝ}
    (ht : StrictMono t) (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ)
    {n : ℕ} (hn : 2 ≤ n) :
    IsL21StepN M α h m ε κ β t F f V φ φhat R n ↔
      φhat n = cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2)) ∧
        IsL21UniformForm M α h m ε κ t F f V φ φhat R n := by
  have hτ : gridStep t n ≠ 0 := (gridStep_pos ht (by omega)).ne'
  have hcap : ∀ p, l21Caputo α t (fun k ↦ φ k p) n =
      l21Kernel α t n n * (φ n p - φ (n - 1) p) +
        ∑ k ∈ Finset.Icc 1 (n - 1), l21Kernel α t n k * (φ k p - φ (k - 1) p) := fun p ↦ by
    have hins : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [l21Caputo_def, hins, Finset.sum_insert (by simp; omega)]
  rw [isL21StepN_iff, isL21UniformForm_iff]
  refine and_congr Iff.rfl (and_congr ⟨fun hpde ↦ ?_, fun hpde p ↦ ?_⟩ ?_)
  · ext p; have hp := hpde p; rw [hcap p, l21WeightGrid_eq_smul] at hp
    simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢; linarith
  · have hp := congrFun hpde p; rw [hcap p, l21WeightGrid_eq_smul]
    simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢; linarith
  · rw [show (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n) =
        (fun p ↦ (φ n - φ (n - 1)) p / gridStep t n) from rfl,
      periodicInner_div_right, ← mul_div_assoc, div_left_inj₀ hτ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Symmetric positive definiteness of the balanced $L2$-$1_\sigma$-sESAV step matrix. -/
theorem l21UniformForm_matrix_posDef (M : ℕ) [NeZero M] {α h m ε κ Vnσ : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0)
    (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hV : 0 ≤ Vnσ) {n : ℕ} (hn : 1 ≤ n) :
    ((l21Kernel α t n n + κ * (1 - l21Sigma α) * m * Vnσ) •
        (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      ((1 - l21Sigma α) * m * ε ^ 2) • periodicLaplacian2DMatrix M h).PosDef := by
  have h1σ : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hB0 : 0 < l21Kernel α t n n := l21Kernel_pos hα0 hα1 ht hn le_rfl
  exact posDef_scalar_sub_smul_periodicLaplacian2DMatrix M (by positivity) (by positivity) hh

/-- Strict diagonal dominance of the balanced $L2$-$1_\sigma$-sESAV step matrix. -/
theorem l21UniformForm_matrix_strictDiagDom (M : ℕ) [NeZero M] {α h m ε κ Vnσ : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0)
    (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hV : 0 ≤ Vnσ) {n : ℕ} (hn : 1 ≤ n) (p : ZMod M × ZMod M) :
    let A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
      (l21Kernel α t n n + κ * (1 - l21Sigma α) * m * Vnσ) •
          (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        ((1 - l21Sigma α) * m * ε ^ 2) • periodicLaplacian2DMatrix M h
    ∑ q ∈ Finset.univ.erase p, |A p q| < |A p p| := by
  have h1σ : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hB0 : 0 < l21Kernel α t n n := l21Kernel_pos hα0 hα1 ht hn le_rfl
  exact strictDiagDom_scalar_sub_smul_periodicLaplacian2DMatrix M (by positivity) (by positivity)
    hh p

/-- Invertibility of the balanced $L2$-$1_\sigma$-sESAV step matrix. -/
theorem l21UniformForm_matrix_isUnit (M : ℕ) [NeZero M] {α h m ε κ Vnσ : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0)
    (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hV : 0 ≤ Vnσ) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((l21Kernel α t n n + κ * (1 - l21Sigma α) * m * Vnσ) •
        (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      ((1 - l21Sigma α) * m * ε ^ 2) • periodicLaplacian2DMatrix M h) :=
  (l21UniformForm_matrix_posDef M hα0 hα1 ht hh hm hκ hV hn).isUnit

private lemma existsUnique_linear_pair (M : ℕ) [NeZero M]
    (A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) (hA : IsUnit A)
    (rhs : ZMod M × ZMod M → ℝ) (g : (ZMod M × ZMod M → ℝ) → ℝ) :
    ∃! sol : (ZMod M × ZMod M → ℝ) × ℝ, A *ᵥ sol.1 = rhs ∧ sol.2 = g sol.1 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨(A⁻¹ *ᵥ rhs, g (A⁻¹ *ᵥ rhs)),
    ⟨by rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, one_mulVec], rfl⟩, ?_⟩
  rintro ⟨u, r⟩ ⟨hu, hr⟩
  have hu' : u = A⁻¹ *ᵥ rhs := by
    rw [← hu, mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, one_mulVec]
  exact Prod.ext hu' (hr.trans (congrArg g hu'))

private noncomputable def l21StepMat (M : ℕ) [NeZero M] (α h m ε κ c : ℝ) (t : ℕ → ℝ)
    (n : ℕ) : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
  (l21Kernel α t n n + κ * (1 - l21Sigma α) * m * c) • (1 : Matrix _ _ ℝ) -
    ((1 - l21Sigma α) * m * ε ^ 2) • periodicLaplacian2DMatrix M h

private noncomputable def l21StepRhs (M : ℕ) [NeZero M] (α h m ε κ Vnσ c : ℝ)
    (f : ℝ → ℝ) (t : ℕ → ℝ) (n : ℕ) (φhatnσ φprev hist : ZMod M × ZMod M → ℝ) :
    ZMod M × ZMod M → ℝ :=
  ((l21Kernel α t n n - κ * l21Sigma α * m * c) • (1 : Matrix _ _ ℝ) +
      (l21Sigma α * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φprev -
    hist + (m * Vnσ) • (κ • φhatnσ + fun p ↦ f (φhatnσ p))

private noncomputable def l21StepNextR (M : ℕ) [NeZero M] (α h κ Vnσ c Rprev : ℝ)
    (f : ℝ → ℝ) (φhatnσ φprev w : ZMod M × ZMod M → ℝ) : ℝ :=
  Rprev +
    (-Vnσ * periodicInner M h (fun p ↦ f (φhatnσ p)) (w - φprev) +
      κ * periodicInner M h
        (fun p ↦ c * ((1 - l21Sigma α) • w + l21Sigma α • φprev) p - Vnσ * φhatnσ p)
        (w - φprev))

private lemma l21Step_general_iff (M : ℕ) [NeZero M] (α h m ε κ : ℝ) {t : ℕ → ℝ}
    {n : ℕ} (hn : 1 ≤ n) (hτ : gridStep t n ≠ 0) (F f V : ℝ → ℝ) (c_stab : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ)
    (u : ZMod M × ZMod M → ℝ) (r : ℝ) :
    let φhatnσ := (1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)
    let Vnσ := V (esavRatio M h F φhatnσ (R (n - 1)))
    let c := c_stab Vnσ
    let hist : ZMod M × ZMod M → ℝ :=
      fun p ↦ ∑ k ∈ Finset.Icc 1 (n - 1), l21Kernel α t n k * (φ k p - φ (k - 1) p)
    ((∀ p, l21Caputo α t (fun k ↦ Function.update φ n u k p) n =
        m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ
            l21WeightGrid α (Function.update φ n u) n) p + Vnσ * f (φhatnσ p) -
          κ * (c * l21WeightGrid α (Function.update φ n u) n p - Vnσ * φhatnσ p))) ∧
      (r - R (n - 1)) / gridStep t n =
        -Vnσ * periodicInner M h (fun p ↦ f (φhatnσ p))
            (fun p ↦ (u p - φ (n - 1) p) / gridStep t n) +
          κ * periodicInner M h
            (fun p ↦ c * l21WeightGrid α (Function.update φ n u) n p - Vnσ * φhatnσ p)
            (fun p ↦ (u p - φ (n - 1) p) / gridStep t n)) ↔
      (l21StepMat M α h m ε κ c t n *ᵥ u =
          l21StepRhs M α h m ε κ Vnσ c f t n φhatnσ (φ (n - 1)) hist ∧
        r = l21StepNextR M α h κ Vnσ c (R (n - 1)) f φhatnσ (φ (n - 1)) u) := by
  intro φhatnσ Vnσ c hist
  have hn1 : n - 1 ≠ n := by omega
  have hw_upd : l21WeightGrid α (Function.update φ n u) n =
      (1 - l21Sigma α) • u + l21Sigma α • φ (n - 1) := by
    rw [l21WeightGrid_eq_smul, Function.update_self, Function.update_of_ne hn1]
  have hcap_upd : ∀ p, l21Caputo α t (fun k ↦ Function.update φ n u k p) n =
      l21Kernel α t n n * (u p - φ (n - 1) p) + hist p := fun p ↦ by
    have hins : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [l21Caputo_def, hins, Finset.sum_insert (by simp; omega), Function.update_self,
      Function.update_of_ne hn1]
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine and_congr ⟨fun hpde ↦ ?_, fun hEq p ↦ ?_⟩ ?_
  · ext p; have hp := hpde p; rw [hcap_upd p, hw_upd] at hp
    simp only [l21StepMat, l21StepRhs, mulVec_add, mulVec_smul, sub_mulVec, add_mulVec,
      smul_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
    linarith
  · have hp := congrFun hEq p; rw [hcap_upd p, hw_upd]
    simp only [l21StepMat, l21StepRhs, mulVec_add, mulVec_smul, sub_mulVec, add_mulVec,
      smul_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
    linarith
  · rw [hw_upd, show (fun p ↦ (u p - φ (n - 1) p) / gridStep t n) =
        (fun p ↦ (u - φ (n - 1)) p / gridStep t n) from rfl,
      periodicInner_div_right, periodicInner_div_right, ← mul_div_assoc, ← mul_div_assoc,
      ← add_div, div_left_inj₀ hτ]
    exact ⟨fun hEq ↦ by dsimp only [l21StepNextR]; linarith,
      fun hEq ↦ by dsimp only [l21StepNextR] at hEq; linarith⟩

/-- Parameterized single-step unique solvability for $L2$-$1_\sigma$-sESAV schemes with
stabilization coefficient `c_stab Vnσ ≥ 0` (covering both balanced `c_stab = id` and
unbalanced `c_stab = fun _ ↦ 1`). -/
theorem l21Step_general_existsUnique (M : ℕ) [NeZero M] {α h m ε κ : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 ≤ m) (hκ : 0 ≤ κ)
    (F f V : ℝ → ℝ) (c_stab : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n)
    (hc_nn : 0 ≤ c_stab (V (esavRatio M h F
      ((1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)) (R (n - 1))))) :
    let φhatnσ := (1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)
    let Vnσ := V (esavRatio M h F φhatnσ (R (n - 1)))
    let c := c_stab Vnσ
    ∃! sol : (ZMod M × ZMod M → ℝ) × ℝ,
      (∀ p, l21Caputo α t (fun k ↦ Function.update φ n sol.1 k p) n =
          m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ
              l21WeightGrid α (Function.update φ n sol.1) n) p + Vnσ * f (φhatnσ p) -
            κ * (c * l21WeightGrid α (Function.update φ n sol.1) n p - Vnσ * φhatnσ p))) ∧
      (sol.2 - R (n - 1)) / gridStep t n =
        -Vnσ * periodicInner M h (fun p ↦ f (φhatnσ p))
            (fun p ↦ (sol.1 p - φ (n - 1) p) / gridStep t n) +
          κ * periodicInner M h
            (fun p ↦ c * l21WeightGrid α (Function.update φ n sol.1) n p - Vnσ * φhatnσ p)
            (fun p ↦ (sol.1 p - φ (n - 1) p) / gridStep t n) := by
  intro φhatnσ Vnσ c
  let hist : ZMod M × ZMod M → ℝ :=
    fun p ↦ ∑ k ∈ Finset.Icc 1 (n - 1), l21Kernel α t n k * (φ k p - φ (k - 1) p)
  let A := l21StepMat M α h m ε κ c t n
  let rhs := l21StepRhs M α h m ε κ Vnσ c f t n φhatnσ (φ (n - 1)) hist
  let g := l21StepNextR M α h κ Vnσ c (R (n - 1)) f φhatnσ (φ (n - 1))
  have hτ : gridStep t n ≠ 0 := (gridStep_pos ht hn).ne'
  obtain ⟨sol, hsol, huniq⟩ := existsUnique_linear_pair M A
    (l21UniformForm_matrix_isUnit M hα0 hα1 ht hh hm hκ hc_nn hn) rhs g
  have hiff := fun s : (ZMod M × ZMod M → ℝ) × ℝ ↦
    l21Step_general_iff M α h m ε κ hn hτ F f V c_stab φ φhat R s.1 s.2
  exact ⟨sol, (hiff sol).mpr hsol, fun s hs ↦ huniq s ((hiff s).mp hs)⟩

/-- Unique solvability of a single balanced $L2$-$1_\sigma$-sESAV step (`IsL21UniformForm`). -/
theorem existsUnique_l21UniformForm_step (M : ℕ) [NeZero M] {α h m ε κ : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 ≤ m) (hκ : 0 ≤ κ)
    (F f V : ℝ → ℝ) (hV : ∀ z, 0 ≤ V z) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃! sol : (ZMod M × ZMod M → ℝ) × ℝ,
      IsL21UniformForm M α h m ε κ t F f V
        (Function.update φ n sol.1) φhat (Function.update R n sol.2) n := by
  have hτ : gridStep t n ≠ 0 := (gridStep_pos ht hn).ne'
  have hn1 : n - 1 ≠ n := by omega
  have hsum_upd : ∀ u p, ∑ k ∈ Finset.Icc 1 (n - 1),
        l21Kernel α t n k * (Function.update φ n u k p - Function.update φ n u (k - 1) p) =
      ∑ k ∈ Finset.Icc 1 (n - 1), l21Kernel α t n k * (φ k p - φ (k - 1) p) := fun u p ↦
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hcap_upd : ∀ u p, l21Caputo α t (fun k ↦ Function.update φ n u k p) n =
      l21Kernel α t n n * (u p - φ (n - 1) p) +
        ∑ k ∈ Finset.Icc 1 (n - 1), l21Kernel α t n k * (φ k p - φ (k - 1) p) := fun u p ↦ by
    have hins : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [l21Caputo_def, hins, Finset.sum_insert (by simp; omega), Function.update_self,
      Function.update_of_ne hn1, hsum_upd]
  convert l21Step_general_existsUnique M (ε := ε) hα0 hα1 ht hh hm hκ F f V id
    φ φhat R hn (hV _) using 1
  ext ⟨u, r⟩; rw [isL21UniformForm_iff]
  simp only [Function.update_self, Function.update_of_ne hn1, hsum_upd]
  refine and_congr ⟨fun hpde p ↦ ?_, fun hEq ↦ ?_⟩ ?_
  · have hp := congrFun hpde p; rw [hcap_upd u p, l21WeightGrid_eq_smul, Function.update_self,
      Function.update_of_ne hn1]
    simp only [id_eq, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢; linarith
  · ext p; have hp := hEq p; rw [hcap_upd u p, l21WeightGrid_eq_smul, Function.update_self,
      Function.update_of_ne hn1] at hp
    simp only [id_eq, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢; linarith
  · rw [show (fun p ↦ (u p - φ (n - 1) p) / gridStep t n) =
        (fun p ↦ (u - φ (n - 1)) p / gridStep t n) from rfl, periodicInner_div_right,
      periodicInner_div_right, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_left_inj₀ hτ]
    simp only [id_eq, periodicInner_def, dotProduct, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    have hsum_eq :
        ∑ i, V (esavRatio M h F ((1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1))
            (R (n - 1))) *
          (h ^ 2 * ((-f (((1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)) i) +
            κ * (l21WeightGrid α (Function.update φ n u) n i -
              ((1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)) i)) *
            (u i - φ (n - 1) i))) =
        ∑ x, (-V (esavRatio M h F ((1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1))
            (R (n - 1))) * (h ^ 2 * (f (((1 - l21Sigma α) • φhat n +
              l21Sigma α • φ (n - 1)) x) * (u x - φ (n - 1) x))) +
          κ * (h ^ 2 * ((V (esavRatio M h F ((1 - l21Sigma α) • φhat n +
              l21Sigma α • φ (n - 1)) (R (n - 1))) *
            l21WeightGrid α (Function.update φ n u) n x -
            V (esavRatio M h F ((1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1))
              (R (n - 1))) *
            ((1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)) x) *
            (u x - φ (n - 1) x)))) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    constructor
    · intro hR; rw [hR, add_sub_cancel_left]; exact hsum_eq
    · intro hR; linarith

private noncomputable def l21GeneralTrajStep (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (c_stab : ℝ → ℝ) (φ₀ φhat₁ : ZMod M × ZMod M → ℝ) (R₀ : ℝ)
    (n : ℕ) (prev : ∀ k, k < n → (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ) × ℝ) :
    (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ) × ℝ :=
  if h0 : n = 0 then (φ₀, φ₀, R₀)
  else
    let φhat_n :=
      if n = 1 then φhat₁
      else cutOffExtrap (gridRatio t n) β
        (prev (n - 1) (by omega)).1 (prev (n - 2) (by omega)).1
    let φprev := (prev (n - 1) (by omega)).1
    let Rprev := (prev (n - 1) (by omega)).2.2
    let φhatnσ := (1 - l21Sigma α) • φhat_n + l21Sigma α • φprev
    let Vnσ := V (esavRatio M h F φhatnσ Rprev)
    let c := c_stab Vnσ
    let hist : ZMod M × ZMod M → ℝ := fun p ↦ ∑ k ∈ Finset.Icc 1 (n - 1),
      l21Kernel α t n k * ((if hk : k < n then (prev k hk).1 p else 0) -
        (if hk1 : k - 1 < n then (prev (k - 1) hk1).1 p else 0))
    let φ_n := (l21StepMat M α h m ε κ c t n)⁻¹ *ᵥ
      l21StepRhs M α h m ε κ Vnσ c f t n φhatnσ φprev hist
    let R_n := l21StepNextR M α h κ Vnσ c Rprev f φhatnσ φprev φ_n
    (φ_n, φhat_n, R_n)

private noncomputable def l21GeneralTraj (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (c_stab : ℝ → ℝ) (φ₀ φhat₁ : ZMod M × ZMod M → ℝ) (R₀ : ℝ) :
    ℕ → (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ) × ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf
    (l21GeneralTrajStep M α h m ε κ β t F f V c_stab φ₀ φhat₁ R₀)

private lemma l21GeneralTraj_zero (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (c_stab : ℝ → ℝ) (φ₀ φhat₁ : ZMod M × ZMod M → ℝ) (R₀ : ℝ) :
    l21GeneralTraj M α h m ε κ β t F f V c_stab φ₀ φhat₁ R₀ 0 = (φ₀, φ₀, R₀) := by
  rw [l21GeneralTraj, WellFounded.fix_eq]; simp [l21GeneralTrajStep]

/-- Parameterized trajectory unique solvability for $L2$-$1_\sigma$-sESAV schemes with
stabilization coefficient `c_stab : ℝ → ℝ` (`0 ≤ c_stab (V z)`), given initial data `(φ₀, R₀)` and
any first-step predictor `φhat₁`. -/
theorem l21SESAV_general_traj_existsUnique (M : ℕ) [NeZero M] {α h m ε κ β : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 ≤ m) (hκ : 0 ≤ κ)
    (F f V : ℝ → ℝ) (c_stab : ℝ → ℝ) (hc_nn : ∀ z, 0 ≤ c_stab (V z))
    (φ₀ φhat₁ : ZMod M × ZMod M → ℝ) (R₀ : ℝ) :
    ∃! tr : (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ),
      tr.1 0 = φ₀ ∧ tr.2.1 0 = φ₀ ∧ tr.2.2 0 = R₀ ∧ tr.2.1 1 = φhat₁ ∧
        (∀ n : ℕ, 2 ≤ n → tr.2.1 n = cutOffExtrap (gridRatio t n) β (tr.1 (n - 1)) (tr.1 (n - 2))) ∧
        (∀ n : ℕ, 1 ≤ n →
          let φhatnσ := (1 - l21Sigma α) • tr.2.1 n + l21Sigma α • tr.1 (n - 1)
          let φnσ := l21WeightGrid α tr.1 n
          let Vnσ := V (esavRatio M h F φhatnσ (tr.2.2 (n - 1)))
          let c := c_stab Vnσ
          (∀ p, l21Caputo α t (fun k ↦ tr.1 k p) n =
              m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φnσ) p + Vnσ * f (φhatnσ p) -
                κ * (c * φnσ p - Vnσ * φhatnσ p))) ∧
          (tr.2.2 n - tr.2.2 (n - 1)) / gridStep t n =
            -Vnσ * periodicInner M h (fun p ↦ f (φhatnσ p))
                (fun p ↦ (tr.1 n p - tr.1 (n - 1) p) / gridStep t n) +
              κ * periodicInner M h (fun p ↦ c * φnσ p - Vnσ * φhatnσ p)
                (fun p ↦ (tr.1 n p - tr.1 (n - 1) p) / gridStep t n)) := by
  let traj := l21GeneralTraj M α h m ε κ β t F f V c_stab φ₀ φhat₁ R₀
  let φ₀' : ℕ → ZMod M × ZMod M → ℝ := fun k ↦ (traj k).1
  let φhat₀' : ℕ → ZMod M × ZMod M → ℝ := fun k ↦ (traj k).2.1
  let R₀' : ℕ → ℝ := fun k ↦ (traj k).2.2
  have h0 : traj 0 = (φ₀, φ₀, R₀) := l21GeneralTraj_zero M α h m ε κ β t F f V c_stab φ₀ φhat₁ R₀
  have hpos : ∀ {n : ℕ}, 1 ≤ n →
      (n = 1 → φhat₀' 1 = φhat₁) ∧
      (2 ≤ n → φhat₀' n = cutOffExtrap (gridRatio t n) β (φ₀' (n - 1)) (φ₀' (n - 2))) ∧
      (let φhatnσ := (1 - l21Sigma α) • φhat₀' n + l21Sigma α • φ₀' (n - 1)
       let φnσ := l21WeightGrid α φ₀' n
       let Vnσ := V (esavRatio M h F φhatnσ (R₀' (n - 1)))
       let c := c_stab Vnσ
       (∀ p, l21Caputo α t (fun k ↦ φ₀' k p) n =
           m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φnσ) p + Vnσ * f (φhatnσ p) -
             κ * (c * φnσ p - Vnσ * φhatnσ p))) ∧
       (R₀' n - R₀' (n - 1)) / gridStep t n =
         -Vnσ * periodicInner M h (fun p ↦ f (φhatnσ p))
             (fun p ↦ (φ₀' n p - φ₀' (n - 1) p) / gridStep t n) +
           κ * periodicInner M h (fun p ↦ c * φnσ p - Vnσ * φhatnσ p)
             (fun p ↦ (φ₀' n p - φ₀' (n - 1) p) / gridStep t n)) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hfix : traj n = l21GeneralTrajStep M α h m ε κ β t F f V c_stab φ₀ φhat₁ R₀ n
        (fun k _ ↦ traj k) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf
        (l21GeneralTrajStep M α h m ε κ β t F f V c_stab φ₀ φhat₁ R₀) n
    have hhat_eq : φhat₀' n =
        if n = 1 then φhat₁ else cutOffExtrap (gridRatio t n) β (φ₀' (n - 1)) (φ₀' (n - 2)) := by
      change (traj n).2.1 = _
      rw [hfix]; simp only [l21GeneralTrajStep, hn0, ↓reduceDIte]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; simpa using hhat_eq
    · intro hn2; have hn1 : n ≠ 1 := by omega
      rw [hhat_eq]; simp only [hn1, ↓reduceIte]
    · let φhatnσ := (1 - l21Sigma α) • φhat₀' n + l21Sigma α • φ₀' (n - 1)
      let Vnσ := V (esavRatio M h F φhatnσ (R₀' (n - 1)))
      let c := c_stab Vnσ
      let A := l21StepMat M α h m ε κ c t n
      let hist : ZMod M × ZMod M → ℝ :=
        fun p ↦ ∑ k ∈ Finset.Icc 1 (n - 1), l21Kernel α t n k * (φ₀' k p - φ₀' (k - 1) p)
      let rhs := l21StepRhs M α h m ε κ Vnσ c f t n φhatnσ (φ₀' (n - 1)) hist
      have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
        (l21UniformForm_matrix_isUnit M hα0 hα1 ht hh hm hκ (hc_nn _) hn)
      have hsum_simp : (fun p ↦ ∑ k ∈ Finset.Icc 1 (n - 1), l21Kernel α t n k *
            ((if hk : k < n then (traj k).1 p else 0) -
              (if hk1 : k - 1 < n then (traj (k - 1)).1 p else 0))) = hist := by
        ext p; exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          have hk_lt : k < n := by omega
          have hk1_lt : k - 1 < n := by omega
          simp only [hk_lt, hk1_lt, ↓reduceDIte]; rfl
      have hφ_eq : φ₀' n = A⁻¹ *ᵥ rhs := by
        change (traj n).1 = _; rw [hfix]; simp only [l21GeneralTrajStep, hn0, ↓reduceDIte]
        have h1 : (if n = 1 then φhat₁ else
            cutOffExtrap (gridRatio t n) β (traj (n - 1)).1 (traj (n - 2)).1) = φhat₀' n :=
          hhat_eq.symm
        simp only [h1, hsum_simp]; rfl
      have hR_eq : R₀' n =
          l21StepNextR M α h κ Vnσ c (R₀' (n - 1)) f φhatnσ (φ₀' (n - 1)) (φ₀' n) := by
        change (traj n).2.2 = _; rw [hfix]; simp only [l21GeneralTrajStep, hn0, ↓reduceDIte]
        have h1 : (if n = 1 then φhat₁ else
            cutOffExtrap (gridRatio t n) β (traj (n - 1)).1 (traj (n - 2)).1) = φhat₀' n :=
          hhat_eq.symm
        have h2 : (A⁻¹ *ᵥ l21StepRhs M α h m ε κ Vnσ c f t n
            ((1 - l21Sigma α) • φhat₀' n + l21Sigma α • (traj (n - 1)).1) (traj (n - 1)).1
            (fun p ↦ ∑ k ∈ Finset.Icc 1 (n - 1), l21Kernel α t n k *
              ((if hk : k < n then (traj k).1 p else 0) -
                (if hk1 : k - 1 < n then (traj (k - 1)).1 p else 0)))) = φ₀' n := by
          simp only [hsum_simp]; exact hφ_eq.symm
        simp only [h1]
        exact congrArg (l21StepNextR M α h κ Vnσ c (R₀' (n - 1)) f φhatnσ (φ₀' (n - 1))) h2
      have hupd : Function.update φ₀' n (φ₀' n) = φ₀' := Function.update_eq_self n φ₀'
      have hτ : gridStep t n ≠ 0 := (gridStep_pos ht hn).ne'
      have hiff := l21Step_general_iff M α h m ε κ hn hτ F f V c_stab φ₀' φhat₀' R₀'
        (φ₀' n) (R₀' n)
      rw [hupd] at hiff
      exact hiff.mpr ⟨by rw [hφ_eq, mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, one_mulVec],
        hR_eq⟩
  refine ⟨(φ₀', φhat₀', R₀'), ⟨congrArg Prod.fst h0, congrArg (fun x ↦ x.2.1) h0,
    congrArg (fun x ↦ x.2.2) h0, (hpos le_rfl).1 rfl, fun n hn2 ↦ (hpos (by omega)).2.1 hn2,
    fun n hn1 ↦ (hpos hn1).2.2⟩, ?_⟩
  rintro ⟨φ, φhat, R⟩ ⟨hφ0, hφhat0, hR0, hφhat1, hcut, hstep⟩
  dsimp only at hφ0 hφhat0 hR0 hφhat1 hcut hstep
  have hall : ∀ n : ℕ, φ n = φ₀' n ∧ φhat n = φhat₀' n ∧ R n = R₀' n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m'
      · exact ⟨hφ0.trans (congrArg Prod.fst h0).symm,
          hφhat0.trans (congrArg (fun x ↦ x.2.1) h0).symm,
          hR0.trans (congrArg (fun x ↦ x.2.2) h0).symm⟩
      · have hn1 : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
        have hhat_eq : φhat (m' + 1) = φhat₀' (m' + 1) := by
          rcases m' with _ | m''
          · exact hφhat1.trans ((hpos le_rfl).1 rfl).symm
          · have hsub1 : m'' + 1 + 1 - 1 = m'' + 1 := by omega
            have hsub2 : m'' + 1 + 1 - 2 = m'' := by omega
            rw [hcut (m'' + 1 + 1) (by omega), (hpos (by omega)).2.1 (by omega),
              hsub1, hsub2, (ih (m'' + 1) (by omega)).1, (ih m'' (by omega)).1]
        have hs1 := hstep (m' + 1) hn1
        have hs2 := (hpos hn1).2.2
        have hm1 : (m' + 1) - 1 = m' := by omega
        have hprev_φ : φ m' = φ₀' m' := (ih m' (Nat.lt_succ_self m')).1
        have hprev_R : R m' = R₀' m' := (ih m' (Nat.lt_succ_self m')).2.2
        have hcap_eq : ∀ p, l21Caputo α t (fun k ↦ φ k p) (m' + 1) =
            l21Caputo α t (fun k ↦ Function.update φ₀' (m' + 1) (φ (m' + 1)) k p) (m' + 1) := by
          intro p; simp only [l21Caputo_def]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          rcases eq_or_lt_of_le hk.2 with rfl | hk_lt
          · rw [Function.update_self, Nat.add_sub_cancel, Function.update_of_ne (by omega),
              hprev_φ]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              (ih k (by omega)).1, (ih (k - 1) (by omega)).1]
        have hw_eq : l21WeightGrid α φ (m' + 1) =
            l21WeightGrid α (Function.update φ₀' (m' + 1) (φ (m' + 1))) (m' + 1) := by
          rw [l21WeightGrid_eq_smul, l21WeightGrid_eq_smul, Function.update_self,
            Function.update_of_ne (by omega), hm1, hprev_φ]
        have hupd2 : Function.update φ₀' (m' + 1) (φ₀' (m' + 1)) = φ₀' :=
          Function.update_eq_self _ _
        have huniq := l21Step_general_existsUnique M (ε := ε) hα0 hα1 ht hh hm hκ F f V c_stab
          φ₀' φhat₀' R₀' hn1 (hc_nn _)
        have heq := huniq.unique (y₁ := (φ (m' + 1), R (m' + 1)))
          (y₂ := (φ₀' (m' + 1), R₀' (m' + 1)))
          (by
            dsimp only
            rw [hm1, hhat_eq, hprev_φ, hprev_R] at hs1
            simp only [hm1]
            refine ⟨fun p ↦ ?_, ?_⟩
            · rw [← hcap_eq p, ← hw_eq]; exact hs1.1 p
            · rw [← hw_eq]; exact hs1.2)
          (by
            dsimp only
            simp only [hm1]
            rw [hupd2]
            exact hs2)
        exact ⟨congrArg Prod.fst heq, hhat_eq, congrArg Prod.snd heq⟩
  exact Prod.ext (funext fun n ↦ (hall n).1)
    (Prod.ext (funext fun n ↦ (hall n).2.1) (funext fun n ↦ (hall n).2.2))

/-- **Unique solvability of the balanced $L2$-$1_\sigma$-sESAV trajectory** given initial data
`(φ₀, R₀)` and any first-step predictor `φhat₁` (Remark 6): Steps 2–6 uniquely determine
`(φ, φhat, R)` for all `n ≥ 0`. -/
theorem existsUnique_l21SESAV_step (M : ℕ) [NeZero M] {α h m ε κ β : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 ≤ m) (hκ : 0 ≤ κ)
    (F f V : ℝ → ℝ) (hV : ∀ z, 0 ≤ V z) (φ₀ φhat₁ : ZMod M × ZMod M → ℝ) (R₀ : ℝ) :
    ∃! tr : (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ),
      tr.1 0 = φ₀ ∧ tr.2.1 0 = φ₀ ∧ tr.2.2 0 = R₀ ∧ tr.2.1 1 = φhat₁ ∧
        IsL21Step1 M α h m ε κ t F f V tr.1 tr.2.1 tr.2.2 ∧
        ∀ n : ℕ, 2 ≤ n → IsL21StepN M α h m ε κ β t F f V tr.1 tr.2.1 tr.2.2 n := by
  have hgen := l21SESAV_general_traj_existsUnique M (ε := ε) (β := β) hα0 hα1 ht hh hm hκ
    F f V id hV φ₀ φhat₁ R₀
  have hstep_iff : ∀ (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ),
      (IsL21Step1 M α h m ε κ t F f V φ φhat R ∧
        ∀ n : ℕ, 2 ≤ n → IsL21StepN M α h m ε κ β t F f V φ φhat R n) ↔
      ((∀ n : ℕ, 2 ≤ n → φhat n = cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2))) ∧
        (∀ n : ℕ, 1 ≤ n →
          let φhatnσ := (1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)
          let φnσ := l21WeightGrid α φ n
          let Vnσ := V (esavRatio M h F φhatnσ (R (n - 1)))
          (∀ p, l21Caputo α t (fun k ↦ φ k p) n =
              m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φnσ) p + Vnσ * f (φhatnσ p) -
                κ * (id Vnσ * φnσ p - Vnσ * φhatnσ p))) ∧
          (R n - R (n - 1)) / gridStep t n =
            -Vnσ * periodicInner M h (fun p ↦ f (φhatnσ p))
                (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n) +
              κ * periodicInner M h (fun p ↦ id Vnσ * φnσ p - Vnσ * φhatnσ p)
                (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n))) := by
    intro φ φhat R
    have hsav_id : ∀ (Vnσ : ℝ) (φhatnσ φnσ v : ZMod M × ZMod M → ℝ),
        Vnσ * periodicInner M h (fun p ↦ -f (φhatnσ p) + κ * (φnσ p - φhatnσ p)) v =
          -Vnσ * periodicInner M h (fun p ↦ f (φhatnσ p)) v +
            κ * periodicInner M h (fun p ↦ id Vnσ * φnσ p - Vnσ * φhatnσ p) v := by
      intro Vnσ φhatnσ φnσ v
      simp only [id_eq, periodicInner_def, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    constructor
    · rintro ⟨hs1, hsN⟩
      refine ⟨fun n hn2 ↦ ((isL21StepN_iff ..).mp (hsN n hn2)).1, fun n hn1 ↦ ?_⟩
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · rw [isL21Step1_iff] at hs1
        refine ⟨fun p ↦ ?_, ?_⟩
        · have hp := hs1.1 p; simp only [Nat.sub_self, id_eq]; linarith
        · simpa only [Nat.sub_self] using hs1.2.trans (hsav_id ..)
      · have hs := (isL21StepN_iff ..).mp (hsN n hn2)
        refine ⟨fun p ↦ ?_, hs.2.2.trans (hsav_id ..)⟩
        have hp := hs.2.1 p; simp only [id_eq]; linarith
    · rintro ⟨hcut, hsys⟩
      refine ⟨?_, fun n hn2 ↦ ?_⟩
      · have hs1 := hsys 1 le_rfl
        rw [isL21Step1_iff]
        refine ⟨fun p ↦ ?_, ?_⟩
        · have hp := hs1.1 p; simp only [Nat.sub_self, id_eq] at hp; linarith
        · simpa only [Nat.sub_self] using hs1.2.trans (hsav_id ..).symm
      · have hs := hsys n (by omega)
        rw [isL21StepN_iff]
        refine ⟨hcut n hn2, fun p ↦ ?_, hs.2.trans (hsav_id ..).symm⟩
        have hp := hs.1 p; simp only [id_eq] at hp; linarith
  convert hgen using 2
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (hstep_iff ..))))

/-- **Full-trajectory unique solvability of the balanced $L2$-$1_\sigma$-sESAV scheme**: under
Theorem 4.3 (Eqs. (4.9)–(4.10)) and `V ≥ 0`,
given initial data `(φ₀, R₀)` with `‖φ₀‖_∞ ≤ β`, there exists a unique balanced trajectory
`(φ, φhat, R)` satisfying `φ 0 = φ₀`, `R 0 = R₀`, `‖φhat 1‖_∞ ≤ β`, and
`IsL21SESAVScheme`. -/
theorem existsUnique_l21SESAVScheme (M : ℕ) [NeZero M] {α h m ε κ β : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε)
    (hκ0 : 0 ≤ κ) (F f V : ℝ → ℝ) (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) (hV : ∀ z, 0 ≤ V z)
    {φ₀ : ZMod M × ZMod M → ℝ} (hφ₀ : gridSupNorm M φ₀ ≤ β)
    (hτ_mbp : gridStep t 1 ≤
      (4 / (11 * l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) * Real.Gamma (2 - α))) ^ (1 / α))
    (hτ_cov : κ = 0 ∨ gridStep t 1 ≤
      (4 / (11 * κ * (1 - l21Sigma α) * m * Real.Gamma (2 - α))) ^ (1 / α))
    (R₀ : ℝ) :
    ∃! tr : (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ZMod M × ZMod M → ℝ) × (ℕ → ℝ),
      tr.1 0 = φ₀ ∧ tr.2.2 0 = R₀ ∧ gridSupNorm M (tr.2.1 1) ≤ β ∧
        IsL21SESAVScheme M α h m ε κ β t F f V tr.1 tr.2.1 tr.2.2 := by
  have hσ0 : 0 ≤ l21Sigma α := by rw [l21Sigma_def]; linarith
  have hσ1 : l21Sigma α ≤ 1 := by rw [l21Sigma_def]; linarith
  obtain ⟨φhat₁, hhat1_ball, hhat1_sol, hhat1_uniq, _⟩ :=
    lem_L21_iter M hα0 hα1 ht hh hm hε hκ0 hf_neg hf_pos hdiff hκ hφ₀ hτ_mbp hτ_cov
  obtain ⟨⟨φ, φhat, R⟩, ⟨hφ0', hhat0', hR0', hhat1', hstep1, hstepN⟩, huniq⟩ :=
    existsUnique_l21SESAV_step M hα0 hα1 ht hh hm.le hκ0 F f V hV φ₀ φhat₁ R₀
  refine ⟨(φ, φhat, R), ⟨hφ0', hR0', hhat1' ▸ hhat1_ball, ?_⟩, ?_⟩
  · rw [isL21SESAVScheme_iff]
    exact ⟨hhat0'.trans hφ0'.symm, hφ0'.symm ▸ hhat1'.symm ▸ hhat1_sol, hstep1, hstepN⟩
  · rintro ⟨φ', φhat', R'⟩ ⟨hφ'0, hR'0, hball', hsch'⟩
    rw [isL21SESAVScheme_iff] at hsch'
    rcases hsch' with ⟨hhat'0, hpred', hstep1', hstepN'⟩
    rw [hφ'0] at hhat'0 hpred'
    have hw_ball : gridSupNorm M ((1 - l21Sigma α) • φhat' 1 + l21Sigma α • φ₀) ≤ β :=
      gridSupNorm_convex_combo_le M hσ0 hσ1 hball' hφ₀
    have hhat1_eq : φhat' 1 = φhat₁ := hhat1_uniq (φhat' 1) hw_ball hpred'
    exact huniq (φ', φhat', R') ⟨hφ'0, hhat'0, hR'0, hhat1_eq, hstep1', hstepN'⟩

end UniformFormAndSolvability

/-! ### 2. Balanced $L2$-$1_\sigma$-sESAV Energy Stability and MBP (Theorems 4.4–4.5) -/

section BalancedEnergyAndMBP

/-- Single-step discrete energy dissipation inequality from the $L2$-$1_\sigma$ PDE and SAV
equations. -/
theorem l21Step_energy_le_of_pde_sav (M : ℕ) [NeZero M] {α h m ε : ℝ} {t : ℕ → ℝ}
    (hα1 : α < 1) (hh : h ≠ 0) (hm : 0 < m)
    (φ : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (k : ℕ) (g : ZMod M × ZMod M → ℝ)
    (hpde : ∀ p, l21Caputo α t (fun j ↦ φ j p) k =
      m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ l21WeightGrid α φ k) p - g p))
    (hsav : R k - R (k - 1) = periodicInner M h g (φ k - φ (k - 1))) :
    discreteEnergy M h ε (φ k) (R k) - discreteEnergy M h ε (φ (k - 1)) (R (k - 1)) ≤
      -(1 / m) *
        periodicInner M h (fun p ↦ l21Caputo α t (fun j ↦ φ j p) k) (φ k - φ (k - 1)) := by
  have hinner : periodicInner M h (fun p ↦ l21Caputo α t (fun j ↦ φ j p) k) (φ k - φ (k - 1)) =
      m * (ε ^ 2 * periodicInner M h (periodicLaplacian2DMatrix M h *ᵥ l21WeightGrid α φ k)
          (φ k - φ (k - 1)) - (R k - R (k - 1))) := by
    rw [hsav]; simp only [periodicInner_def, dotProduct, Pi.sub_apply]
    have hsum : ∑ p : ZMod M × ZMod M, l21Caputo α t (fun j ↦ φ j p) k * (φ k p - φ (k - 1) p) =
        m * (ε ^ 2 * ∑ p : ZMod M × ZMod M,
            (periodicLaplacian2DMatrix M h *ᵥ l21WeightGrid α φ k) p * (φ k p - φ (k - 1) p) -
          ∑ p : ZMod M × ZMod M, g p * (φ k p - φ (k - 1) p)) := by
      simp_rw [hpde]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum]; ring
  have hbal : R k - R (k - 1) - ε ^ 2 * periodicInner M h
        (periodicLaplacian2DMatrix M h *ᵥ l21WeightGrid α φ k) (φ k - φ (k - 1)) =
      -(1 / m) *
        periodicInner M h (fun p ↦ l21Caputo α t (fun j ↦ φ j p) k) (φ k - φ (k - 1)) := by
    rw [hinner]; have hmne := hm.ne'; field_simp; ring
  have hgreen := neg_periodicInner_periodicLaplacian2DMatrix_weighted M (l21Sigma α) hh
    (φ k) (φ (k - 1))
  rw [← l21WeightGrid_eq_smul] at hgreen
  have hgrad_nn : 0 ≤ ((1 - 2 * l21Sigma α) / 2) * periodicGradNormSq M h (φ k - φ (k - 1)) :=
    mul_nonneg (by rw [l21Sigma_def]; linarith) (periodicGradNormSq_nonneg M h _)
  have hlap_ge := mul_le_mul_of_nonneg_left
    (by linarith : (1 / 2) * periodicGradNormSq M h (φ k) -
        (1 / 2) * periodicGradNormSq M h (φ (k - 1)) ≤
      -periodicInner M h (periodicLaplacian2DMatrix M h *ᵥ l21WeightGrid α φ k) (φ k - φ (k - 1)))
    (sq_nonneg ε)
  rw [discreteEnergy_def, discreteEnergy_def]; linarith

private lemma sum_Icc_sub_telescope (E : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (E k - E (k - 1)) = E n - E 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), Nat.add_sub_cancel, ih]; ring

/-- Global discrete energy stability deduced by telescoping single-step bounds and invoking
`lem_L21_DC_positive_2D_sum_nonneg`. -/
theorem l21Step_energy_decrease_of_step_le (M : ℕ) [NeZero M] {α h m ε : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hm : 0 < m)
    (φ : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k)
    (hstep : ∀ k ∈ Finset.Icc 1 n,
      discreteEnergy M h ε (φ k) (R k) - discreteEnergy M h ε (φ (k - 1)) (R (k - 1)) ≤
        -(1 / m) *
          periodicInner M h (fun p ↦ l21Caputo α t (fun j ↦ φ j p) k) (φ k - φ (k - 1))) :
    discreteEnergy M h ε (φ n) (R n) ≤ discreteEnergy M h ε (φ 0) (R 0) := by
  have hsum := Finset.sum_le_sum hstep
  rw [sum_Icc_sub_telescope (fun k ↦ discreteEnergy M h ε (φ k) (R k)) n,
    ← Finset.mul_sum] at hsum
  have hneg := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / m))
    (lem_L21_DC_positive_2D_sum_nonneg M hα0 hα1 h ht φ n hr)
  linarith

/-- Unconditional discrete energy stability of the balanced $L2$-$1_\sigma$-sESAV scheme under
adjacent step ratios $r_k \ge r_* = 4036 / 10000$ ($2 \le k \le n$):
$\mathcal{E}_h[\phi^n, R^n] \le \mathcal{E}_h[\phi^0, R^0]$. -/
theorem thm_energy_L21 (M : ℕ) [NeZero M] {α h m ε κ β : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m)
    {F f V : ℝ → ℝ} {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hsch : IsL21SESAVScheme M α h m ε κ β t F f V φ φhat R)
    (n : ℕ) (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    discreteEnergy M h ε (φ n) (R n) ≤ discreteEnergy M h ε (φ 0) (R 0) := by
  rw [isL21SESAVScheme_iff] at hsch; rcases hsch with ⟨_, _, hstep1, hstepN⟩
  refine l21Step_energy_decrease_of_step_le M hα0 hα1 ht hm φ R n hr fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have huni : IsL21UniformForm M α h m ε κ t F f V φ φhat R k := by
    rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · exact (l21Step1_iff_l21UniformForm M α h m ε κ ht F f V φ φhat R).mp hstep1
    · exact ((l21StepN_iff_l21UniformForm M α h m ε κ β ht F f V φ φhat R (by omega)).mp
        (hstepN k (by omega))).2
  set φhatkσ := (1 - l21Sigma α) • φhat k + l21Sigma α • φ (k - 1)
  set Vkσ := V (esavRatio M h F φhatkσ (R (k - 1)))
  set g : ZMod M × ZMod M → ℝ :=
    fun p ↦ Vkσ * (-f (φhatkσ p) + κ * (l21WeightGrid α φ k p - φhatkσ p))
  refine l21Step_energy_le_of_pde_sav M hα1 hh hm φ R k g ?_ ?_
  · rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · rw [isL21Step1_iff] at hstep1
      intro p; rw [hstep1.1 p]; simp only [g, φhatkσ, Vkσ, Nat.sub_self]; ring
    · have hkN := hstepN k (by omega); rw [isL21StepN_iff] at hkN
      intro p; rw [hkN.2.1 p]; simp only [g, φhatkσ, Vkσ]; ring
  · rw [isL21UniformForm_iff] at huni; rw [huni.2, add_sub_cancel_left]
    simp only [periodicInner_def, dotProduct, Pi.sub_apply, g, φhatkσ, Vkσ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring

private lemma sum_Icc_kernel_diff_add (K : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 (m - 1), (K (j + 1) - K j) + K 1 = K m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hins : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [hins, Finset.sum_insert (by simp; omega)]; linarith

private lemma abs_l21Xi_le (M : ℕ) [NeZero M] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℕ → ℝ} (ht : StrictMono t) {k : ℕ} (hk : 2 ≤ k)
    (hr : ∀ j, 2 ≤ j → j ≤ k → 4 / 7 ≤ gridRatio t j)
    {φ : ℕ → ZMod M × ZMod M → ℝ} {β : ℝ} (hprev : ∀ j < k, gridSupNorm M (φ j) ≤ β) :
    gridSupNorm M (fun p ↦ ∑ j ∈ Finset.Icc 1 (k - 2),
          (l21Kernel α t k (j + 1) - l21Kernel α t k j) * φ j p +
          l21Kernel α t k 1 * φ 0 p) ≤ l21Kernel α t k (k - 1) * β :=
  (gridSupNorm_le_iff M).mpr fun p ↦ by
    refine (abs_add_le _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl).trans ?_)
    have hsum_le : ∑ j ∈ Finset.Icc 1 (k - 2),
          |(l21Kernel α t k (j + 1) - l21Kernel α t k j) * φ j p| ≤
        ∑ j ∈ Finset.Icc 1 (k - 2), (l21Kernel α t k (j + 1) - l21Kernel α t k j) * β :=
      Finset.sum_le_sum fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have hd : 0 < l21Kernel α t k (j + 1) - l21Kernel α t k j :=
          sub_pos.mpr (l21Kernel_strictMono hα0 hα1 ht (k := j + 1) (by omega) (by omega) hr)
        rw [abs_mul, abs_of_pos hd]
        exact mul_le_mul_of_nonneg_left
          ((abs_le_gridSupNorm M (φ j) p).trans (hprev j (by omega))) hd.le
    have h0_le : |l21Kernel α t k 1 * φ 0 p| ≤ l21Kernel α t k 1 * β := by
      have hB1 := l21Kernel_pos hα0 hα1 ht le_rfl (by omega : 1 ≤ k)
      rw [abs_mul, abs_of_pos hB1]
      exact mul_le_mul_of_nonneg_left
        ((abs_le_gridSupNorm M (φ 0) p).trans (hprev 0 (by omega))) hB1.le
    have htele : ∑ j ∈ Finset.Icc 1 (k - 2), (l21Kernel α t k (j + 1) - l21Kernel α t k j) +
        l21Kernel α t k 1 = l21Kernel α t k (k - 1) := by
      simpa only [show k - 1 - 1 = k - 2 by omega] using
        sum_Icc_kernel_diff_add (l21Kernel α t k) (m := k - 1) (by omega)
    have hcomb : ∑ j ∈ Finset.Icc 1 (k - 2), (l21Kernel α t k (j + 1) - l21Kernel α t k j) * β +
        l21Kernel α t k 1 * β = l21Kernel α t k (k - 1) * β := by
      rw [← Finset.sum_mul, ← add_mul, htele]
    linarith

/-- Single-step $L^\infty$ bound for a general stabilized $L2$-$1_\sigma$-sESAV step with
stabilization coefficient `c_stab ≥ 0` and auxiliary weight `Vkσ ≥ 0`. -/
theorem l21_mbp_step_general (M : ℕ) [NeZero M] {α h m ε κ β Vkσ c_stab : ℝ}
    {t : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0)
    (hm : 0 < m) (hκ0 : 0 ≤ κ) (hV_nn : 0 ≤ Vkσ) (hc_nn : 0 ≤ c_stab)
    {f : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    {φ : ℕ → ZMod M × ZMod M → ℝ} {φhatkσ : ZMod M × ZMod M → ℝ}
    {k : ℕ} (hk1 : 1 ≤ k) (hr : ∀ j, 2 ≤ j → j ≤ k → 4 / 7 ≤ gridRatio t j)
    (hprev : ∀ j < k, gridSupNorm M (φ j) ≤ β) (hφhatkσ : gridSupNorm M φhatkσ ≤ β)
    (hB0_gt : (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * c_stab) < l21Kernel α t k k)
    (hpde : ∀ p, l21Caputo α t (fun j ↦ φ j p) k =
      m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ l21WeightGrid α φ k) p +
        Vkσ * f (φhatkσ p) - κ * (c_stab * l21WeightGrid α φ k p - Vkσ * φhatkσ p))) :
    (l21Kernel α t k k + κ * (1 - l21Sigma α) * m * c_stab) * gridSupNorm M (φ k) ≤
      (l21Kernel α t k k + κ * (1 - l21Sigma α) * m * c_stab) * β +
        κ * m * (Vkσ - c_stab) * β := by
  have hσ_pos : 0 < l21Sigma α := by rw [l21Sigma_def]; linarith
  have h1σ_pos : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hσ_le : l21Sigma α ≤ 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hlam : 0 < l21Kernel α t k k + κ * (1 - l21Sigma α) * m * c_stab := by
    have := l21Kernel_pos hα0 hα1 ht hk1 le_rfl
    have : 0 ≤ κ * (1 - l21Sigma α) * m * c_stab := by positivity
    linarith
  have hcoerc := mul_gridSupNorm_le_gridSupNorm_sub_smul M hlam.le
    (by positivity : 0 ≤ (1 - l21Sigma α) * m * ε ^ 2) hh (φ k)
  have hreact : gridSupNorm M ((m * Vkσ) • (κ • φhatkσ + fun p ↦ f (φhatkσ p))) ≤
      m * Vkσ * (κ * β) := by
    rw [gridSupNorm_smul, abs_of_nonneg (mul_nonneg hm.le hV_nn)]
    refine mul_le_mul_of_nonneg_left ((gridSupNorm_le_iff M).mpr fun p ↦ ?_)
      (mul_nonneg hm.le hV_nn)
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm] using
      lem_MBP_right hf_neg hf_pos hdiff hκ
        (abs_le.mp ((abs_le_gridSupNorm M φhatkσ p).trans hφhatkσ))
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hsys : ((l21Kernel α t 1 1 + κ * (1 - l21Sigma α) * m * c_stab) • (1 : Matrix _ _ ℝ) -
            ((1 - l21Sigma α) * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ 1 =
          ((l21Kernel α t 1 1 - κ * l21Sigma α * m * c_stab) • (1 : Matrix _ _ ℝ) +
              (l21Sigma α * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ 0 +
            (m * Vkσ) • (κ • φhatkσ + fun p ↦ f (φhatkσ p)) := by
      ext p; have hp := hpde p; rw [l21Caputo_one, l21WeightGrid_eq_smul] at hp
      simp only [Nat.sub_self, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add,
        mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢; linarith
    have hcfl : 4 * (l21Sigma α * m * ε ^ 2) / h ^ 2 ≤
        l21Kernel α t 1 1 - κ * l21Sigma α * m * c_stab := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_le hm.le)
        (by positivity : 0 ≤ 4 * ε ^ 2 / h ^ 2 + κ * c_stab)
      linarith [show 4 * (l21Sigma α * m * ε ^ 2) / h ^ 2 + κ * l21Sigma α * m * c_stab =
        l21Sigma α * m * (4 * ε ^ 2 / h ^ 2 + κ * c_stab) by ring]
    have hμ_nn : 0 ≤ l21Kernel α t 1 1 - κ * l21Sigma α * m * c_stab :=
      le_trans (by positivity : 0 ≤ 4 * (l21Sigma α * m * ε ^ 2) / h ^ 2) hcfl
    rw [hsys] at hcoerc
    have hM1 : gridSupNorm M (((l21Kernel α t 1 1 - κ * l21Sigma α * m * c_stab) •
        (1 : Matrix _ _ ℝ) + (l21Sigma α * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ 0) ≤
        (l21Kernel α t 1 1 - κ * l21Sigma α * m * c_stab) * β := (gridSupNorm_le_iff M).mpr fun p ↦
      by
        have hbd := abs_scalar_add_smul_periodicLaplacian2DMatrix_mulVec_le M
          (by positivity : 0 ≤ l21Sigma α * m * ε ^ 2) hh hcfl (φ 0) p
        rw [← gridSupNorm_def] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_left (hprev 0 Nat.zero_lt_one) hμ_nn)
    linarith [hcoerc.trans (gridSupNorm_add_le M _ _)]
  · have hsep := l21Kernel_sub_prev_gt hα0 hα1 ht (by omega) hr
    set Xi : ZMod M × ZMod M → ℝ := fun p ↦ ∑ j ∈ Finset.Icc 1 (k - 2),
      (l21Kernel α t k (j + 1) - l21Kernel α t k j) * φ j p + l21Kernel α t k 1 * φ 0 p
    have hsys : ((l21Kernel α t k k + κ * (1 - l21Sigma α) * m * c_stab) • (1 : Matrix _ _ ℝ) -
            ((1 - l21Sigma α) * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ k =
          ((l21Kernel α t k k - l21Kernel α t k (k - 1) - κ * l21Sigma α * m * c_stab) •
              (1 : Matrix _ _ ℝ) +
              (l21Sigma α * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ (k - 1) +
            (Xi + (m * Vkσ) • (κ • φhatkσ + fun p ↦ f (φhatkσ p))) := by
      ext p; have hp := hpde p
      rw [l21Caputo_split α t (fun j ↦ φ j p) (by omega), l21WeightGrid_eq_smul] at hp
      simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Xi] at hp ⊢; linarith
    have hmul_sep : l21Sigma α * m * (4 * ε ^ 2 / h ^ 2 + κ * c_stab) <
        (l21Sigma α / (1 - l21Sigma α)) * l21Kernel α t k k := by
      have h1 := mul_lt_mul_of_pos_left hB0_gt (div_pos hσ_pos h1σ_pos)
      have heq : (l21Sigma α / (1 - l21Sigma α)) *
          ((1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * c_stab)) =
          l21Sigma α * m * (4 * ε ^ 2 / h ^ 2 + κ * c_stab) := by
        have hne := h1σ_pos.ne'; field_simp
      rwa [heq] at h1
    have hcfl : 4 * (l21Sigma α * m * ε ^ 2) / h ^ 2 ≤
        l21Kernel α t k k - l21Kernel α t k (k - 1) - κ * l21Sigma α * m * c_stab := by
      linarith [show 4 * (l21Sigma α * m * ε ^ 2) / h ^ 2 + κ * l21Sigma α * m * c_stab =
        l21Sigma α * m * (4 * ε ^ 2 / h ^ 2 + κ * c_stab) by ring]
    have hμ_nn : 0 ≤ l21Kernel α t k k - l21Kernel α t k (k - 1) - κ * l21Sigma α * m * c_stab :=
      le_trans (by positivity : 0 ≤ 4 * (l21Sigma α * m * ε ^ 2) / h ^ 2) hcfl
    rw [hsys] at hcoerc
    have hM2 : gridSupNorm M (((l21Kernel α t k k - l21Kernel α t k (k - 1) -
        κ * l21Sigma α * m * c_stab) • (1 : Matrix _ _ ℝ) +
        (l21Sigma α * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ (k - 1)) ≤
        (l21Kernel α t k k - l21Kernel α t k (k - 1) - κ * l21Sigma α * m * c_stab) * β :=
      (gridSupNorm_le_iff M).mpr fun p ↦ by
        have hbd := abs_scalar_add_smul_periodicLaplacian2DMatrix_mulVec_le M
          (by positivity : 0 ≤ l21Sigma α * m * ε ^ 2) hh hcfl (φ (k - 1)) p
        rw [← gridSupNorm_def] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_left (hprev (k - 1) (by omega)) hμ_nn)
    have hXi := abs_l21Xi_le M hα0 hα1 ht (by omega) hr hprev
    linarith [hcoerc.trans (gridSupNorm_add_le M _ _),
      gridSupNorm_add_le M Xi ((m * Vkσ) • (κ • φhatkσ + fun p ↦ f (φhatkσ p)))]

/-- Discrete maximum-bound principle for the balanced $L2$-$1_\sigma$-sESAV scheme under
`r_j ≥ 4 / 7`, Eq. (4.17), and `‖φhat 1‖_∞ ≤ β`: if `‖φ 0‖_∞ ≤ β`, then
`‖φ k‖_∞ ≤ β` for every `k ≤ n`. -/
theorem thm_MBP_L21 (M : ℕ) [NeZero M] {α h m ε κ β K1 K2 : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε)
    (hβ : 0 < β) (hκ0 : 0 ≤ κ) {F f V : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) (hV : IsAuxFunctional V K1 K2)
    {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hsch : IsL21SESAVScheme M α h m ε κ β t F f V φ φhat R)
    (n : ℕ) (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j)
    (hτ : ∀ k, 1 ≤ k → k ≤ n → gridStep t k ≤
      (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * K2) *
        Real.Gamma (2 - α))) ^ (1 / α))
    (hφ₀ : gridSupNorm M (φ 0) ≤ β) (hφhat1 : gridSupNorm M (φhat 1) ≤ β) :
    ∀ k ≤ n, gridSupNorm M (φ k) ≤ β := by
  have hσ_pos : 0 < l21Sigma α := by rw [l21Sigma_def]; linarith
  have h1σ_pos : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hK2_pos : 0 < K2 := hV.K2_pos
  have hC_pos : 0 < (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * K2) :=
    mul_pos (mul_pos h1σ_pos hm) (by
      have : 0 < 4 * ε ^ 2 / h ^ 2 := div_pos (by positivity) (sq_pos_of_ne_zero hh); nlinarith)
  rw [isL21SESAVScheme_iff] at hsch; rcases hsch with ⟨_, _, hstep1, hstepN⟩
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact hφ₀
    · have hk1 : 1 ≤ k := hk_pos
      have hprev : ∀ j < k, gridSupNorm M (φ j) ≤ β := fun j hjk ↦ ih j hjk (by omega)
      have hB0_gt := l21Kernel_diag_gt_of_step_le hα0 hα1 hC_pos ht hk1
        (by simpa only [mul_assoc] using hτ k hk1 hkn)
      set φhatkσ := (1 - l21Sigma α) • φhat k + l21Sigma α • φ (k - 1)
      set Vkσ := V (esavRatio M h F φhatkσ (R (k - 1)))
      have hV_nn : 0 ≤ Vkσ := hV.nonneg _; have hV_le : Vkσ ≤ K2 := hV.le_K2 _
      have hφhatk : gridSupNorm M (φhat k) ≤ β := by
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · exact hφhat1
        · have hkN := hstepN k (by omega); rw [isL21StepN_iff] at hkN
          rw [hkN.1]; exact gridSupNorm_cutOffExtrap_le M _ hβ.le _ _
      have hφhatkσ := gridSupNorm_convex_combo_le M hσ_pos.le (by rw [l21Sigma_def]; linarith)
        hφhatk (hprev (k - 1) (by omega))
      have hB0_V : (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * Vkσ) < l21Kernel α t k k := by
        have hle : 4 * ε ^ 2 / h ^ 2 + κ * Vkσ ≤ 4 * ε ^ 2 / h ^ 2 + κ * K2 := by nlinarith
        linarith [mul_le_mul_of_nonneg_left hle (mul_nonneg h1σ_pos.le hm.le)]
      have hpde : ∀ p, l21Caputo α t (fun j ↦ φ j p) k =
          m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ l21WeightGrid α φ k) p +
            Vkσ * f (φhatkσ p) - κ * (Vkσ * l21WeightGrid α φ k p - Vkσ * φhatkσ p)) := by
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · rw [isL21Step1_iff] at hstep1
          intro p; rw [hstep1.1 p]; simp only [φhatkσ, Vkσ, Nat.sub_self]; ring
        · have hkN := hstepN k (by omega); rw [isL21StepN_iff] at hkN
          intro p; rw [hkN.2.1 p]; simp only [φhatkσ, Vkσ]; ring
      have hbd := l21_mbp_step_general M hα0 hα1 ht hh hm hκ0 hV_nn hV_nn hf_neg hf_pos hdiff hκ
        hk1 (fun j hj2 hjk ↦ hr j hj2 (hjk.trans hkn)) hprev hφhatkσ hB0_V hpde
      have hlam : 0 < l21Kernel α t k k + κ * (1 - l21Sigma α) * m * Vkσ := by
        have := l21Kernel_pos hα0 hα1 ht hk1 le_rfl
        have : 0 ≤ κ * (1 - l21Sigma α) * m * Vkσ := by positivity
        linarith
      exact le_of_mul_le_mul_left (by simpa only [sub_self, mul_zero, zero_mul, add_zero] using hbd)
        hlam

/-- Under `1 ≤ K2`, the $L2$-$1_\sigma$ MBP time-step restriction at `k = 1` implies both the
predictor MBP step restriction and the predictor contraction step restriction. -/
theorem step_le_implies_inner_and_cov {α h m ε κ K2 : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε) (hκ0 : 0 ≤ κ)
    (hK2 : 1 ≤ K2)
    (hτ1 : gridStep t 1 ≤
      (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * K2) *
        Real.Gamma (2 - α))) ^ (1 / α)) :
    gridStep t 1 ≤
        (4 / (11 * l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) * Real.Gamma (2 - α))) ^ (1 / α) ∧
      (κ = 0 ∨ gridStep t 1 ≤
        (4 / (11 * κ * (1 - l21Sigma α) * m * Real.Gamma (2 - α))) ^ (1 / α)) := by
  have hσ_pos : 0 < l21Sigma α := by rw [l21Sigma_def]; linarith
  have h1σ_pos : 0 < 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hσ_le : l21Sigma α ≤ 1 - l21Sigma α := by rw [l21Sigma_def]; linarith
  have hΓ : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < 4 * ε ^ 2 / h ^ 2 := div_pos (by positivity) (sq_pos_of_ne_zero hh)
  have h1α : 0 ≤ 1 / α := div_nonneg zero_le_one hα0.le
  have hm1σ : 0 < (1 - l21Sigma α) * m := mul_pos h1σ_pos hm
  constructor
  · refine hτ1.trans (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) h1α)
    have hA : l21Sigma α * m * (κ + 4 * ε ^ 2 / h ^ 2) ≤
        (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * K2) := by
      have : κ + 4 * ε ^ 2 / h ^ 2 ≤ 4 * ε ^ 2 / h ^ 2 + κ * K2 := by nlinarith
      have : l21Sigma α * m ≤ (1 - l21Sigma α) * m := by nlinarith
      nlinarith
    nlinarith
  · rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
    · exact Or.inl rfl
    · refine Or.inr (hτ1.trans (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) h1α))
      have hA : κ * (1 - l21Sigma α) * m ≤
          (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * K2) := by
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : κ ≤ 4 * ε ^ 2 / h ^ 2 + κ * K2)
          hm1σ.le]
      nlinarith

/-- Self-contained variant of `thm_MBP_L21` when `φhat 1` is the limit of `IsL21PredIterSeq`,
deriving `‖φhat 1‖_∞ ≤ β` from Eq. (4.17) and `1 ≤ K2` via `lem_L21_iter`. -/
theorem thm_MBP_L21_of_predIter (M : ℕ) [NeZero M] {α h m ε κ β K1 K2 : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε)
    (hβ : 0 < β) (hκ0 : 0 ≤ κ) {F f V : ℝ → ℝ} (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) (hV : IsAuxFunctional V K1 K2)
    {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hsch : IsL21SESAVScheme M α h m ε κ β t F f V φ φhat R)
    {n : ℕ} (hn : 1 ≤ n) (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j)
    (hτ : ∀ k, 1 ≤ k → k ≤ n → gridStep t k ≤
      (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * K2) *
        Real.Gamma (2 - α))) ^ (1 / α))
    (hφ₀ : gridSupNorm M (φ 0) ≤ β) {ψseq : ℕ → ZMod M × ZMod M → ℝ}
    (hseq : IsL21PredIterSeq M α h m ε κ t f (φ 0) ψseq)
    (hlim : Tendsto ψseq atTop (𝓝 (φhat 1))) :
    ∀ k ≤ n, gridSupNorm M (φ k) ≤ β := by
  obtain ⟨hτ_mbp, hτ_cov⟩ := step_le_implies_inner_and_cov hα0 hα1 hh hm hε hκ0
    (hV.eval_one ▸ hV.le_K2 1) (hτ 1 le_rfl hn)
  obtain ⟨φhat₁, hφhat₁_mbp, _, _, hconv⟩ :=
    lem_L21_iter M hα0 hα1 ht hh hm hε hκ0 hf_neg hf_pos hdiff hκ hφ₀ hτ_mbp hτ_cov
  exact thm_MBP_L21 M hα0 hα1 ht hh hm hε hβ hκ0 hf_neg hf_pos hdiff hκ hV hsch n hr hτ hφ₀
    (tendsto_nhds_unique hlim (hconv ψseq hseq).2.1 ▸ hφhat₁_mbp)

/-- Self-contained variant of `thm_MBP_L21` under `IsPotentialMonotone dom f β`, deriving
`‖φhat 1‖_∞ ≤ β` directly from `IsL21PredSolution`. -/
theorem thm_MBP_L21_of_isPotentialMonotone (M : ℕ) [NeZero M] {α h m ε κ β K1 K2 : ℝ} {t : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : StrictMono t) (hh : h ≠ 0) (hm : 0 < m) (hε : 0 < ε)
    (hκ0 : 0 ≤ κ) {dom : Set ℝ} {F f V : ℝ → ℝ} (hpot : IsPotentialMonotone dom f β)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ) (hV : IsAuxFunctional V K1 K2)
    {φ φhat : ℕ → ZMod M × ZMod M → ℝ} {R : ℕ → ℝ}
    (hsch : IsL21SESAVScheme M α h m ε κ β t F f V φ φhat R)
    (hdom : ∀ p, ((1 - l21Sigma α) • φhat 1 + l21Sigma α • φ 0) p ∈ dom)
    {n : ℕ} (hn : 1 ≤ n) (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j)
    (hτ : ∀ k, 1 ≤ k → k ≤ n → gridStep t k ≤
      (4 / (11 * (1 - l21Sigma α) * m * (4 * ε ^ 2 / h ^ 2 + κ * K2) *
        Real.Gamma (2 - α))) ^ (1 / α))
    (hφ₀ : gridSupNorm M (φ 0) ≤ β) :
    ∀ k ≤ n, gridSupNorm M (φ k) ≤ β := by
  obtain ⟨hτ_mbp, hτ_cov⟩ := step_le_implies_inner_and_cov hα0 hα1 hh hm hε hκ0
    (hV.eval_one ▸ hV.le_K2 1) (hτ 1 le_rfl hn)
  obtain ⟨φhat₁, hφhat₁_mbp, _, huniq, _⟩ :=
    lem_L21_iter M hα0 hα1 ht hh hm hε hκ0 hpot.apply_neg_beta.ge hpot.apply_beta.le
      hdiff hκ hφ₀ hτ_mbp hτ_cov
  have hpred := ((isL21SESAVScheme_iff ..).mp hsch).2.1
  have hw_mbp := l21PredSolution_mbp_of_isPotentialMonotone M hα0 hα1 ht hh hm hpot hφ₀ hdom hpred
  exact thm_MBP_L21 M hα0 hα1 ht hh hm hε hpot.beta_pos hκ0 hpot.apply_neg_beta.ge
    hpot.apply_beta.le hdiff hκ hV hsch n hr hτ hφ₀ (huniq (φhat 1) hw_mbp hpred ▸ hφhat₁_mbp)

end BalancedEnergyAndMBP

end Papers.arxiv_2508_19965
